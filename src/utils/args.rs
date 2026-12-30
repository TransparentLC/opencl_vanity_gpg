use clap::{Parser, ValueEnum};
use pgp::types::KeyVersion;
use std::sync::LazyLock;

pub static ARGS: LazyLock<Args> = LazyLock::new(if cfg!(debug_assertions) {
    Args::default
} else {
    Args::parse
});

#[derive(Parser, Debug)]
#[command(version, about, long_about = None)]
pub struct Args {
    /// Cipher suite of the vanity key
    /// ed25519, ecdsa-****, rsa**** => V4 Primary key
    /// cv25519,  ecdh-****          => V4 Subkey
    /// mldsa65-ed25519, slhdsa-shake-128s
    /// slhdsa-shake-128f            => V6 Primary key
    /// mlkem768-x25519              => V6 Subkey
    /// ed25519-v6                   => V6 non-PQC Primary key
    /// cv25519-v6                   => V6 non-PQC Subkey
    /// Use sq (Sequoia-PGP) CLI for further editing of the key.
    #[arg(short, long, default_value_t, value_enum, verbatim_doc_comment)]
    pub cipher_suite: CipherSuite,

    /// OpenPGP compatible user ID
    #[arg(short, long, default_value_t = String::from("Dummy <dummy@example.com>"))]
    pub user_id: String,

    /// A pattern less than 40 chars (V4) or 64 chars (V6) for matching fingerprints
    /// > Format:
    /// * 0-9A-F are fixed, G-Z are wildcards
    /// * Other chars will be ignored
    /// * Case insensitive
    /// > Example:
    /// * 11XXXX** may output a fingerprint ends with 11222234 or 11AAAABF
    /// * 11XXYYZZ may output a fingerprint ends with 11223344 or 11AABBCC
    #[arg(short, long, verbatim_doc_comment)]
    pub pattern: Option<String>,

    /// OpenCL kernel function for uint h[5] for matching fingerprints
    /// Ignore the pattern and no estimate is given if this has been set
    /// > Example:
    /// * (h[4] & 0xFFFF)     == 0x1234     outputs a fingerprint ends with 1234
    /// * (h[0] & 0xFFFF0000) == 0xABCD0000 outputs a fingerprint starts with ABCD
    #[arg(short, long, verbatim_doc_comment)]
    pub filter: Option<String>,

    /// The dir where the vanity keys are saved
    #[arg(short, long)]
    pub output: Option<String>,

    /// Device ID to use
    #[arg(short, long)]
    pub device: Option<usize>,

    /// Adjust it to maximum your device's usage
    #[arg(short, long)]
    pub gpu_thread: Option<usize>,

    /// Increase this for keygen-bounded ciphers. Defaults to 1
    /// Likely useful for: slhdsa-shake-128s, slhdsa-shake-128f
    #[arg(short = 'j', long)]
    pub cpu_thread: Option<usize>,

    /// Adjust it to maximum your device's usage
    #[arg(short, long, default_value_t = 1 << 9)]
    pub iteration: usize,

    /// Exit after a specified time in seconds
    #[arg(long)]
    pub timeout: Option<f64>,

    /// Exit after getting a vanity key
    #[arg(long, default_value_t = false)]
    pub oneshot: bool,

    /// Don't print progress
    #[arg(long, default_value_t = false)]
    pub no_progress: bool,

    /// Don't print armored secret key
    #[arg(long, default_value_t = false)]
    pub no_secret_key_logging: bool,

    /// Show available OpenCL devices then exit
    #[arg(long, default_value_t = false)]
    pub list_device: bool,

    /// Generate keys with future timestamps instead of past timestamps
    /// When true: search from start_timestamp forward in time (start_timestamp + 0 to max_time_range)
    /// When false: search from start_timestamp backward in time (start_timestamp - max_time_range to start_timestamp - 0)
    #[arg(long, default_value_t = false, verbatim_doc_comment)]
    pub future_timestamp: bool,

    /// Custom timestamp to start searching from (Unix timestamp)
    /// This is the base time point from which the search begins
    /// If not specified, uses current time as the starting point
    /// Example: 1640995200 (Jan 1, 2022 00:00:00 UTC)
    #[arg(long, verbatim_doc_comment)]
    pub start_timestamp: Option<i64>,

    /// Maximum time range to search in seconds
    /// future_timestamp =  true: search from start_timestamp to (start_timestamp + max_time_range)
    /// future_timestamp = false: search from (start_timestamp - max_time_range) to start_timestamp
    #[arg(long, verbatim_doc_comment)]
    pub max_time_range: Option<u32>,
}

impl Default for Args {
    fn default() -> Self {
        Self {
            cipher_suite: CipherSuite::Ed25519,
            user_id: String::from("Dummy <dummy@example.com>"),
            pattern: Some(String::from("XXXYYYZZZWWW")),
            filter: None,
            output: None,
            device: None,
            gpu_thread: None,
            cpu_thread: None,
            iteration: 512,
            timeout: None,
            oneshot: true,
            no_progress: true,
            no_secret_key_logging: false,
            list_device: false,
            future_timestamp: false,
            start_timestamp: None,
            max_time_range: None,
        }
    }
}

/// Cipher Suites
#[derive(ValueEnum, Default, Clone, Copy, Debug)]
#[clap(rename_all = "kebab_case")]
pub enum CipherSuite {
    // V4
    #[default]
    Ed25519,
    Cv25519,
    RSA2048,
    RSA3072,
    RSA4096,
    EcdhP256,
    EcdhP384,
    EcdhP521,
    EcdsaP256,
    EcdsaP384,
    EcdsaP521,
    // V6
    Ed25519V6,
    Cv25519V6,
    #[value(name = "mldsa65-ed25519")]
    MlDsa65Ed25519,
    #[value(name = "slhdsa-shake-128s")]
    SlhDsaShake128s,
    #[value(name = "slhdsa-shake-128f")]
    SlhDsaShake128f,
    #[value(name = "mlkem768-x25519")]
    MlKem768X25519,
}

impl CipherSuite {
    /// Key version whose packet framing the suite's fingerprints use.
    /// Exhaustive on purpose: a new suite must state its version here.
    pub fn key_version(&self) -> KeyVersion {
        match self {
            CipherSuite::Ed25519
            | CipherSuite::Cv25519
            | CipherSuite::RSA2048
            | CipherSuite::RSA3072
            | CipherSuite::RSA4096
            | CipherSuite::EcdhP256
            | CipherSuite::EcdhP384
            | CipherSuite::EcdhP521
            | CipherSuite::EcdsaP256
            | CipherSuite::EcdsaP384
            | CipherSuite::EcdsaP521 => KeyVersion::V4,
            CipherSuite::Ed25519V6
            | CipherSuite::Cv25519V6
            | CipherSuite::MlDsa65Ed25519
            | CipherSuite::SlhDsaShake128s
            | CipherSuite::SlhDsaShake128f
            | CipherSuite::MlKem768X25519 => KeyVersion::V6,
        }
    }

    /// Fingerprint width in bytes; fixed by the hash the key version uses
    /// (RFC 9580 Table 12).
    pub fn fingerprint_len(&self) -> usize {
        match self.key_version() {
            KeyVersion::V4 => 20,
            KeyVersion::V6 => 32,
            version => {
                panic!("unsupported key version ({version:?}) when deriving fingerprint len")
            }
        }
    }
}
