use anyhow::bail;
use log::*;
use ocl::{Buffer, Device, Platform, ProQue};
use pgp::types::{KeyDetails, KeyVersion};
use std::{
    fs,
    path::Path,
    sync::{mpsc::*, LazyLock},
    thread,
    time::Instant,
};
use utils::ARGS;
use utils::*;

mod utils;

fn main() -> anyhow::Result<()> {
    let bars = init_logger();

    debug!("{:#?}", LazyLock::force(&ARGS));

    let device_list = utils::DeviceList::new()?;

    if ARGS.list_device {
        info!("Available OpenCL devices: \n");
        for (i, device) in device_list.iter().enumerate() {
            println!("Device #{i} - {device:?}");
        }
        return Ok(());
    }

    let device = match ARGS.device {
        Some(i) => device_list[i].device,
        None => Device::first(Platform::default())?,
    };

    info!("Using device: {}", device.name()?);

    let dimension = match ARGS.gpu_thread {
        Some(v) => v,
        None => match device.info(ocl::core::DeviceInfo::MaxWorkItemSizes)? {
            ocl::core::DeviceInfoResult::MaxWorkItemSizes(wgs) => {
                let dimension = usize::max(wgs[0] * wgs[1], 1048576);
                info!("Auto set thread: {dimension}");
                dimension
            }
            _ => unreachable!(),
        },
    };

    let iteration = ARGS.iteration;

    // Determine the starting timestamp
    let start_timestamp = ARGS
        .start_timestamp
        .unwrap_or_else(|| chrono::Utc::now().timestamp());

    // Use the user-specified time range instead of dimension * iteration
    info!(
        "Starting search from {} and going {} in time{}",
        chrono::DateTime::from_timestamp(start_timestamp, 0)
            .unwrap_or_else(chrono::Utc::now)
            .to_rfc3339_opts(chrono::SecondsFormat::Millis, true),
        if ARGS.future_timestamp {
            "forward"
        } else {
            "backward"
        },
        if ARGS.max_time_range.is_some() {
            format!(" (up to {} seconds)", ARGS.max_time_range.unwrap())
        } else {
            "".to_string()
        },
    );

    if ARGS.output.is_none() {
        if ARGS.no_secret_key_logging {
            warn!(
                "No output dir given and you disabled secret key logging. You have no chance to save generated vanity keys."
            );
        } else {
            warn!("No output dir given. Generated vanity keys will not be saved.");
        }
    }

    if let Some(ref output_dir) = ARGS.output {
        if !Path::new(output_dir).is_dir() {
            warn!("Output directory does not exist, creating it: {output_dir}");
            fs::create_dir_all(output_dir)?;
        }
    }

    let pattern = match &ARGS.pattern {
        Some(pattern) => Some(HashPattern::new(
            pattern,
            ARGS.cipher_suite.fingerprint_len(),
        )?),
        None => None,
    };

    let (filter, estimate) = match &ARGS.filter {
        Some(filter) => (filter.clone(), None),
        None => match &pattern {
            Some(p) => (p.filter.clone(), Some(p.possibliity)),
            None => bail!("No filter or pattern given"),
        },
    };
    debug!("Filter: {filter}");

    let mut rng = rand::rng();

    match ARGS.cipher_suite {
        CipherSuite::RSA2048 | CipherSuite::RSA3072 | CipherSuite::RSA4096 => {
            warn!("Generating RSA vanity keys is not recommended. Too slow!")
        }
        _ => (),
    };

    // Set the initial timestamp for the key
    // Ensure we use the full timestamp value, not truncated
    let initial_timestamp = if start_timestamp > u32::MAX as i64 {
        // If timestamp is too large for u32, we need to handle this carefully
        // For now, use the current approach but ensure we're aware of the limitation
        warn!(
            "Timestamp {} is too large for u32, may cause unexpected behavior",
            start_timestamp
        );
        start_timestamp as u32
    } else {
        start_timestamp as u32
    };

    info!(
        "Using base timestamp: {} ({})",
        initial_timestamp,
        chrono::DateTime::from_timestamp(initial_timestamp as i64, 0)
            .unwrap_or_else(chrono::Utc::now)
            .to_rfc3339_opts(chrono::SecondsFormat::Millis, true)
    );

    let mut candidate = VanityCandidate::new(
        ARGS.cipher_suite,
        ARGS.user_id.clone(),
        initial_timestamp,
        &mut rng,
    );

    let mut hashdata = pad_hashdata(candidate.hashdata());
    let hashdata_len = hashdata.len();

    let (tx_hashdata, rx_hashdata) = channel::<Vec<u32>>();
    let (tx_result, rx_result) = channel::<Option<u32>>();

    let mut hashed = 0;
    let mut start = Instant::now();

    let mut shader = [
        format!("#define FILTER(h) ({filter})"),
        format!("#define CHUNK ({})", hashdata_len / 16),
        format!(
            "#define FUTURE_MODE ({})",
            if ARGS.future_timestamp { 1 } else { 0 }
        ),
    ]
    .join("\n");
    shader.push('\n');
    let shader_static = match ARGS.cipher_suite.key_version() {
        KeyVersion::V4 => std::include_str!("shader/sha1.cl"),
        KeyVersion::V6 => std::include_str!("shader/sha256.cl"),
        _ => panic!("unsupported key version, no shader"),
    };
    shader.push_str(shader_static);

    let pro_que = ProQue::builder()
        .src(shader)
        .device(device)
        .dims(dimension)
        .build()?;

    let buffer_result = Buffer::<u32>::builder()
        .queue(pro_que.queue().clone())
        .len(1)
        .fill_val(0)
        .build()?;

    let buffer_hashdata = Buffer::<u32>::builder()
        .queue(pro_que.queue().clone())
        .len(hashdata_len)
        .build()?;

    thread::spawn(move || {
        opencl_thread(
            buffer_result,
            buffer_hashdata,
            pro_que,
            rx_hashdata,
            tx_result,
        )
    });

    let bench_size = std::cmp::min(
        (dimension * iteration) as u64,
        ARGS.max_time_range.map(|x| x as u64).unwrap_or(u64::MAX),
    );
    let bar = bars.add(init_progress_bar(estimate));

    // Setup keygen threads
    let keygen_threads = ARGS.cpu_thread.unwrap_or(1).max(1);
    let (tx_cand, rx_cand) = sync_channel::<(VanityCandidate, Vec<u32>)>(keygen_threads);
    let mut generators = Vec::new();
    for _ in 0..keygen_threads {
        let tx_cand = tx_cand.clone();
        let user_id = ARGS.user_id.clone();
        generators.push(thread::spawn(move || {
            keygen_thread(tx_cand, ARGS.cipher_suite, user_id, initial_timestamp);
        }));
    }
    drop(tx_cand);

    loop {
        let (candidate_next, hashdata_next) = rx_cand.recv()?;
        debug!("Send key to OpenCL thread");
        tx_hashdata.send(hashdata)?;

        debug!("Receive result from OpenCL thread");
        let vanity_timestamp = rx_result.recv()?;
        hashed += bench_size;

        let elapsed = start.elapsed().as_secs_f64();
        bar.inc(bench_size);

        if let Some(vanity_timestamp) = vanity_timestamp {
            let vanity_key = candidate.finalize(vanity_timestamp, &mut rng);

            if match &pattern {
                Some(pattern) => vanity_key.check_pattern(pattern),
                None => true,
            } {
                vanity_key.log_state();

                match estimate {
                    Some(estimate) => info!(
                        "Hashed: {} ({:.02}x) Time: {:.02}s Speed: {} hash/s",
                        format_number(hashed as f64),
                        (hashed as f64) / estimate,
                        elapsed,
                        format_number((hashed as f64) / elapsed),
                    ),
                    None => info!(
                        "Hashed: {} Time: {:.02}s Speed: {} hash/s",
                        format_number(hashed as f64),
                        elapsed,
                        format_number((hashed as f64) / elapsed),
                    ),
                }

                if let Some(ref output_dir) = ARGS.output {
                    fs::write(
                        Path::new(output_dir).join(format!(
                            "{}-sec.asc",
                            hex::encode_upper(
                                vanity_key.secret_key.primary_key.fingerprint().as_bytes()
                            )
                        )),
                        vanity_key.to_armored_string()?,
                    )?;
                }

                if ARGS.oneshot {
                    bar.finish();
                    bars.clear()?;
                    break;
                }

                hashed = 0;
                bar.reset();
                start = Instant::now();
            }
        }

        if let Some(timeout) = ARGS.timeout {
            if elapsed > timeout {
                info!("Timeout!");
                break;
            }
        }

        candidate = candidate_next;
        hashdata = hashdata_next;
    }

    Ok(())
}

fn opencl_thread(
    buffer_result: Buffer<u32>,
    buffer_hashdata: Buffer<u32>,
    pro_que: ProQue,
    rx_hashdata: Receiver<Vec<u32>>,
    tx_result: Sender<Option<u32>>,
) {
    let mut vec = vec![0; buffer_result.len()];
    let kernel_name = match ARGS.cipher_suite.key_version() {
        KeyVersion::V4 => "vanity_sha1",
        KeyVersion::V6 => "vanity_sha256",
        _ => panic!("unsupported key version when creating kernel"),
    };
    let kernel = pro_que
        .kernel_builder(kernel_name)
        .arg(&buffer_hashdata)
        .arg(&buffer_result)
        .arg(ARGS.iteration as u64)
        .arg(ARGS.max_time_range.unwrap_or(0))
        .build()
        .unwrap();

    debug!("OpenCL thread ready");
    while let Ok(hashdata) = rx_hashdata.recv() {
        buffer_result.cmd().fill(0, None).enq().unwrap();
        buffer_hashdata.write(&hashdata).enq().unwrap();

        unsafe {
            kernel.enq().unwrap();
        }

        buffer_result.read(&mut vec).enq().unwrap();

        tx_result
            .send(match vec[0] {
                0 => None,
                x => Some(x),
            })
            .unwrap();
    }
    debug!("OpenCL thread quit");
}

fn keygen_thread(
    tx_candidate: SyncSender<(VanityCandidate, Vec<u32>)>,
    cipher_suite: CipherSuite,
    user_id: String,
    initial_timestamp: u32,
) {
    let mut rng = rand::rng();
    loop {
        let candidate =
            VanityCandidate::new(cipher_suite, user_id.clone(), initial_timestamp, &mut rng);
        let hashdata = pad_hashdata(candidate.hashdata());
        if tx_candidate.send((candidate, hashdata)).is_err() {
            break;
        }
    }
    debug!("keygen thread exited");
}
