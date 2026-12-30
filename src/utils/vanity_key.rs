use anyhow::Result;
use byteorder::{BigEndian, ByteOrder};
use log::{debug, info};
use pgp::{
    composed::{
        ArmorOptions, Deserializable, EncryptionCaps, KeyDetails, KeyType, SecretKeyParamsBuilder,
        SignedSecretKey, SignedSecretSubKey, SubkeyParamsBuilder,
    },
    crypto::{
        ecc_curve::ECCCurve, hash::HashAlgorithm, public_key::PublicKeyAlgorithm,
        sym::SymmetricKeyAlgorithm,
    },
    packet::{self, KeyFlags, SecretKey, SecretSubkey, UserId},
    ser::Serialize,
    types::{
        CompressionAlgorithm, KeyDetails as _, KeyVersion, PacketHeaderVersion, Password,
        PublicParams, SecretParams, Timestamp,
    },
};
use rand::CryptoRng;
use smallvec::{smallvec, SmallVec};

use crate::ARGS;

use super::{CipherSuite, HashPattern};

fn preferred_sym_algs() -> SmallVec<[SymmetricKeyAlgorithm; 8]> {
    smallvec![
        SymmetricKeyAlgorithm::AES256,
        SymmetricKeyAlgorithm::AES192,
        SymmetricKeyAlgorithm::AES128,
    ]
}

fn preferred_hash_algs() -> SmallVec<[HashAlgorithm; 8]> {
    smallvec![
        HashAlgorithm::Sha512,
        HashAlgorithm::Sha384,
        HashAlgorithm::Sha256,
        HashAlgorithm::Sha224,
    ]
}

fn preferred_comp_algs() -> SmallVec<[CompressionAlgorithm; 8]> {
    smallvec![
        CompressionAlgorithm::ZLIB,
        CompressionAlgorithm::BZip2,
        CompressionAlgorithm::ZIP,
        CompressionAlgorithm::Uncompressed,
    ]
}

fn build_key_hashdata(
    created_at: u32,
    algorithm: PublicKeyAlgorithm,
    public_params: &PublicParams,
    version: KeyVersion,
) -> Vec<u8> {
    match version {
        KeyVersion::V4 => build_v4_hashdata(created_at, algorithm, public_params),
        KeyVersion::V6 => build_v6_hashdata(created_at, algorithm, public_params),
        _ => panic!("unsupported key version: {version:?}"),
    }
}

fn build_v4_hashdata(
    created_at: u32,
    algorithm: PublicKeyAlgorithm,
    public_params: &PublicParams,
) -> Vec<u8> {
    let mut hashdata = vec![0x99, 0, 0, 0x04, 0, 0, 0, 0];
    BigEndian::write_u32(&mut hashdata[4..8], created_at);
    hashdata.push(algorithm.into());
    public_params.to_writer(&mut hashdata).unwrap();
    let packet_len = (hashdata.len() - 3) as u16;
    BigEndian::write_u16(&mut hashdata[1..3], packet_len);
    hashdata
}

fn build_v6_hashdata(
    created_at: u32,
    algorithm: PublicKeyAlgorithm,
    public_params: &PublicParams,
) -> Vec<u8> {
    // Based on RFC9580, 5.5.4.3
    let mut pp = Vec::new();
    public_params.to_writer(&mut pp).unwrap();

    let mut res = Vec::with_capacity(15 + pp.len());
    res.push(0x9B); // a.1, packet tag
    res.extend_from_slice(&((10 + pp.len()) as u32).to_be_bytes()); // a.2, count
    res.push(0x06); // b, version
    res.extend_from_slice(&created_at.to_be_bytes()); // c, creation time
    res.push(algorithm.into()); // d, algorithm
    res.extend_from_slice(&(pp.len() as u32).to_be_bytes()); // e, 4 byte key length
    res.extend_from_slice(&pp); // f, key itself

    res
}

/// Get the data used to calculate the fingerprint of a private key
fn build_secret_key_hashdata(secret_key: impl pgp::types::KeyDetails) -> Vec<u8> {
    build_key_hashdata(
        secret_key.created_at().as_secs(),
        secret_key.algorithm(),
        secret_key.public_params(),
        secret_key.version(),
    )
}

fn primary_key_type(cipher_suite: CipherSuite) -> Option<KeyType> {
    match cipher_suite {
        // V4
        CipherSuite::Ed25519 => Some(KeyType::Ed25519Legacy),
        CipherSuite::EcdsaP256 => Some(KeyType::ECDSA(ECCCurve::P256)),
        CipherSuite::EcdsaP384 => Some(KeyType::ECDSA(ECCCurve::P384)),
        CipherSuite::EcdsaP521 => Some(KeyType::ECDSA(ECCCurve::P521)),
        CipherSuite::RSA2048 => Some(KeyType::Rsa(2048)),
        CipherSuite::RSA3072 => Some(KeyType::Rsa(3072)),
        CipherSuite::RSA4096 => Some(KeyType::Rsa(4096)),
        CipherSuite::Cv25519
        | CipherSuite::EcdhP256
        | CipherSuite::EcdhP384
        | CipherSuite::EcdhP521 => None,
        // V6
        CipherSuite::Ed25519V6 => Some(KeyType::Ed25519),
        CipherSuite::MlDsa65Ed25519 => Some(KeyType::MlDsa65Ed25519),
        CipherSuite::SlhDsaShake128s => Some(KeyType::SlhDsaShake128s),
        CipherSuite::SlhDsaShake128f => Some(KeyType::SlhDsaShake128f),
        CipherSuite::Cv25519V6 | CipherSuite::MlKem768X25519 => None,
    }
}

fn encryption_subkey_type(cipher_suite: CipherSuite) -> Option<KeyType> {
    match cipher_suite {
        // V4
        CipherSuite::Ed25519 | CipherSuite::Cv25519 => {
            Some(KeyType::ECDH(ECCCurve::Curve25519Legacy))
        }
        CipherSuite::EcdsaP256 | CipherSuite::EcdhP256 => Some(KeyType::ECDH(ECCCurve::P256)),
        CipherSuite::EcdsaP384 | CipherSuite::EcdhP384 => Some(KeyType::ECDH(ECCCurve::P384)),
        CipherSuite::EcdsaP521 | CipherSuite::EcdhP521 => Some(KeyType::ECDH(ECCCurve::P521)),
        CipherSuite::RSA2048 | CipherSuite::RSA3072 | CipherSuite::RSA4096 => None,
        // V6
        CipherSuite::Ed25519V6 => Some(KeyType::X25519),
        CipherSuite::SlhDsaShake128s
        | CipherSuite::SlhDsaShake128f
        | CipherSuite::MlDsa65Ed25519 => Some(KeyType::MlKem768X25519),
        CipherSuite::Cv25519V6 | CipherSuite::MlKem768X25519 => None,
    }
}

fn sign_key(
    mut rng: impl CryptoRng,
    primary_key: SecretKey,
    details: KeyDetails,
    secret_subkeys: Vec<(SecretSubkey, KeyFlags)>,
) -> Result<SignedSecretKey> {
    let password = Password::empty();
    let pubkey = primary_key.public_key();
    let details = details.sign(&mut rng, &primary_key, &pubkey, &password)?;
    let mut signed_subkeys = Vec::new();
    for (subkey, keyflags) in secret_subkeys {
        let signature = subkey.sign(&mut rng, &primary_key, &pubkey, &password, keyflags, None)?;
        signed_subkeys.push(SignedSecretSubKey::new(subkey, vec![signature]));
    }
    Ok(SignedSecretKey::new(
        primary_key,
        details,
        vec![],
        signed_subkeys,
    ))
}

pub struct PrimaryCandidate {
    pub cipher_suite: CipherSuite,
    pub user_id: String,
    pub key_type: KeyType,
    pub created_at: u32,
    pub public_params: PublicParams,
    pub secret_params: SecretParams,
}

impl PrimaryCandidate {
    fn new(
        cipher_suite: CipherSuite,
        user_id: String,
        created_at: u32,
        mut rng: impl CryptoRng,
    ) -> Self {
        let key_type = primary_key_type(cipher_suite)
            .expect("PrimaryCandidate only supports primary-key cipher suites");
        let (public_params, secret_params) = key_type.generate(&mut rng).unwrap();
        Self {
            cipher_suite,
            user_id,
            key_type,
            created_at,
            public_params,
            secret_params,
        }
    }

    fn hashdata(&self) -> Vec<u8> {
        build_key_hashdata(
            self.created_at,
            self.key_type.to_alg(),
            &self.public_params,
            self.cipher_suite.key_version(),
        )
    }

    fn finalize(self, timestamp: u32, mut rng: impl CryptoRng) -> VanitySecretKey {
        let version = self.cipher_suite.key_version();
        let dt = Timestamp::from_secs(timestamp);

        let primary_packet = packet::SecretKey::new(
            packet::PublicKey::new(
                self.cipher_suite.key_version(),
                self.key_type.to_alg(),
                dt,
                None,
                self.public_params,
            )
            .unwrap(),
            self.secret_params,
        );

        let mut primary_flags = KeyFlags::default();
        primary_flags.set_certify(true);
        primary_flags.set_sign(true);
        if matches!(
            self.cipher_suite,
            CipherSuite::RSA2048 | CipherSuite::RSA3072 | CipherSuite::RSA4096
        ) {
            primary_flags.set_encrypt_comms(true);
            primary_flags.set_encrypt_storage(true);
        }

        let details = KeyDetails::new(
            Some(UserId::from_str(PacketHeaderVersion::default(), &self.user_id).unwrap()),
            vec![],
            vec![],
            primary_flags,
            packet::Features::default(),
            preferred_sym_algs(),
            preferred_hash_algs(),
            preferred_comp_algs(),
            smallvec![],
        );

        let mut secret_subkeys = vec![];
        if let Some(subkey_type) = encryption_subkey_type(self.cipher_suite) {
            let (sub_pub, sub_sec) = subkey_type.generate(&mut rng).unwrap();
            let sub_packet = packet::SecretSubkey::new(
                packet::PublicSubkey::new(version, subkey_type.to_alg(), dt, None, sub_pub)
                    .unwrap(),
                sub_sec,
            )
            .unwrap();
            let mut subkey_flags = KeyFlags::default();
            subkey_flags.set_encrypt_storage(true);
            subkey_flags.set_encrypt_comms(true);
            secret_subkeys.push((sub_packet, subkey_flags));
        }

        let secret_key =
            sign_key(&mut rng, primary_packet.unwrap(), details, secret_subkeys).unwrap();
        assert_eq!(secret_key.version(), version);

        VanitySecretKey {
            cipher_suite: self.cipher_suite,
            secret_key,
        }
    }
}

/// Candidate held in memory while GPU searches timestamps.
/// Primary-key modes skip subkey generation and self-signing until a match is found.
pub enum VanityCandidate {
    Primary(PrimaryCandidate),
    Full(VanitySecretKey),
}

impl VanityCandidate {
    pub fn new(
        cipher_suite: CipherSuite,
        user_id: String,
        initial_timestamp: u32,
        mut rng: impl CryptoRng,
    ) -> Self {
        if primary_key_type(cipher_suite).is_some() {
            Self::Primary(PrimaryCandidate::new(
                cipher_suite,
                user_id,
                initial_timestamp,
                rng,
            ))
        } else {
            let mut key = VanitySecretKey::new(cipher_suite, user_id, &mut rng);
            key.edit_timestamp(initial_timestamp, &mut rng);
            Self::Full(key)
        }
    }

    pub fn hashdata(&self) -> Vec<u8> {
        match self {
            Self::Primary(c) => c.hashdata(),
            Self::Full(k) => k.hashdata(),
        }
    }

    pub fn finalize(self, timestamp: u32, mut rng: impl CryptoRng) -> VanitySecretKey {
        match self {
            Self::Primary(c) => c.finalize(timestamp, rng),
            Self::Full(mut k) => {
                k.edit_timestamp(timestamp, &mut rng);
                k
            }
        }
    }
}

pub struct VanitySecretKey {
    pub cipher_suite: CipherSuite,
    pub secret_key: SignedSecretKey,
}

impl VanitySecretKey {
    pub fn new(cipher_suite: CipherSuite, user_id: String, mut rng: impl CryptoRng) -> Self {
        let mut secret_key_params_builder = SecretKeyParamsBuilder::default();
        secret_key_params_builder
            .preferred_symmetric_algorithms(preferred_sym_algs())
            .preferred_hash_algorithms(preferred_hash_algs())
            .preferred_compression_algorithms(preferred_comp_algs())
            .can_certify(true)
            .can_sign(true)
            .primary_user_id(user_id);

        match cipher_suite {
            // V4
            CipherSuite::Cv25519 | CipherSuite::Ed25519 => {
                let mut subkey_params_builder = SubkeyParamsBuilder::default();
                subkey_params_builder
                    .key_type(KeyType::ECDH(ECCCurve::Curve25519Legacy))
                    .can_encrypt(EncryptionCaps::All);
                secret_key_params_builder
                    .key_type(KeyType::Ed25519Legacy)
                    .subkey(subkey_params_builder.build().unwrap());
            }
            CipherSuite::EcdhP256
            | CipherSuite::EcdsaP256
            | CipherSuite::EcdhP384
            | CipherSuite::EcdsaP384
            | CipherSuite::EcdhP521
            | CipherSuite::EcdsaP521 => {
                let curve = match cipher_suite {
                    CipherSuite::EcdhP256 | CipherSuite::EcdsaP256 => ECCCurve::P256,
                    CipherSuite::EcdhP384 | CipherSuite::EcdsaP384 => ECCCurve::P384,
                    CipherSuite::EcdhP521 | CipherSuite::EcdsaP521 => ECCCurve::P521,
                    _ => unreachable!(),
                };
                let mut subkey_params_builder = SubkeyParamsBuilder::default();
                subkey_params_builder
                    .key_type(KeyType::ECDH(curve.clone()))
                    .can_encrypt(EncryptionCaps::All);
                secret_key_params_builder
                    .key_type(KeyType::ECDSA(curve.clone()))
                    .subkey(subkey_params_builder.build().unwrap());
            }
            CipherSuite::RSA2048 | CipherSuite::RSA3072 | CipherSuite::RSA4096 => {
                let bits = match cipher_suite {
                    CipherSuite::RSA2048 => 2048,
                    CipherSuite::RSA3072 => 3072,
                    CipherSuite::RSA4096 => 4096,
                    _ => unreachable!(),
                };
                secret_key_params_builder
                    .key_type(KeyType::Rsa(bits))
                    .can_encrypt(EncryptionCaps::All);
            }
            // V6
            CipherSuite::Cv25519V6 => {
                let mut subkey_params_builder = SubkeyParamsBuilder::default();
                subkey_params_builder
                    .version(KeyVersion::V6)
                    .key_type(KeyType::X25519)
                    .can_encrypt(EncryptionCaps::All);
                secret_key_params_builder
                    .version(KeyVersion::V6)
                    .key_type(KeyType::Ed25519)
                    .subkey(subkey_params_builder.build().unwrap());
            }
            CipherSuite::MlKem768X25519 => {
                let mut subkey_params_builder = SubkeyParamsBuilder::default();
                subkey_params_builder
                    .version(KeyVersion::V6)
                    .key_type(KeyType::MlKem768X25519)
                    .can_encrypt(EncryptionCaps::All);
                secret_key_params_builder
                    .version(KeyVersion::V6)
                    .key_type(KeyType::Ed25519)
                    .subkey(subkey_params_builder.build().unwrap());
            }
            CipherSuite::Ed25519V6
            | CipherSuite::MlDsa65Ed25519
            | CipherSuite::SlhDsaShake128s
            | CipherSuite::SlhDsaShake128f => {
                unreachable!()
            }
        }

        let secret_key_params = secret_key_params_builder.build().unwrap();
        let secret_key = secret_key_params.generate(&mut rng).unwrap();
        assert_eq!(secret_key.version(), cipher_suite.key_version());

        Self {
            cipher_suite,
            secret_key,
        }
    }

    pub fn edit_timestamp(&mut self, timestamp: u32, mut rng: impl CryptoRng) {
        // RFC 9580 - OpenPGP
        // 4. Packet Syntax
        // https://datatracker.ietf.org/doc/html/rfc9580#name-packet-syntax
        let mut secret_key_bytes = self.secret_key.to_bytes().unwrap();
        let mut packet_read_pos: usize = 0;
        while packet_read_pos < secret_key_bytes.len() {
            let cipher_type_byte = secret_key_bytes[packet_read_pos];
            debug!("cipher_type_byte = {:#04X}", cipher_type_byte);
            packet_read_pos += 1;
            let (size, size_length) = match cipher_type_byte >> 6 {
                0b10 => match cipher_type_byte & 0b00000011 {
                    0 => (secret_key_bytes[packet_read_pos] as usize, 1),
                    1 => (
                        BigEndian::read_u16(&secret_key_bytes[packet_read_pos..packet_read_pos + 2])
                            as usize,
                        2,
                    ),
                    2 => (
                        BigEndian::read_u32(&secret_key_bytes[packet_read_pos..packet_read_pos + 4])
                            as usize,
                        4,
                    ),
                    3 => unimplemented!("Indeterminate length"),
                    _ => unreachable!(),
                },
                0b11 => match secret_key_bytes[packet_read_pos] {
                    x if x < 192 => (secret_key_bytes[packet_read_pos] as usize, 1),
                    x if x < 224 => (
                        (((secret_key_bytes[packet_read_pos] - 192) as usize) << 8)
                            + (secret_key_bytes[packet_read_pos + 1] as usize)
                            + 192,
                        2,
                    ),
                    255 => (
                        BigEndian::read_u32(
                            &secret_key_bytes[packet_read_pos + 1..packet_read_pos + 5],
                        ) as usize,
                        5,
                    ),
                    _ => unimplemented!("Partial body length"),
                },
                _ => unreachable!(),
            };
            debug!("size = {size}, size_length = {size_length}");
            packet_read_pos += size_length;
            let packet_type = match cipher_type_byte >> 6 {
                0b10 => (cipher_type_byte & 0b00111100) >> 2,
                0b11 => cipher_type_byte & 0b00111111,
                _ => unreachable!(),
            };
            debug!("packet_type = {packet_type:#04X}");
            // 0x05 => Secret-Key Packet
            // 0x07 => Secret-Subkey Packet
            if [0x05, 0x07].contains(&packet_type) {
                BigEndian::write_u32(
                    &mut secret_key_bytes[packet_read_pos + 1..packet_read_pos + 5],
                    timestamp,
                );
            }
            packet_read_pos += size;
        }

        // The signature of this key is invalid because only the timestamp is modified
        let edited_key = SignedSecretKey::from_bytes(&secret_key_bytes[..]).unwrap();

        // Re-sign the key
        let mut subkey_flags = KeyFlags::default();
        subkey_flags.set_encrypt_storage(true);
        subkey_flags.set_encrypt_comms(true);
        self.secret_key = sign_key(
            &mut rng,
            edited_key.primary_key,
            edited_key.details.as_unsigned(),
            edited_key
                .secret_subkeys
                .into_iter()
                .map(|e| (e.key, subkey_flags.clone()))
                .collect(),
        )
        .unwrap();
    }

    pub fn hashdata(&self) -> Vec<u8> {
        match self.cipher_suite {
            CipherSuite::Ed25519
            | CipherSuite::EcdsaP256
            | CipherSuite::EcdsaP384
            | CipherSuite::EcdsaP521
            | CipherSuite::RSA2048
            | CipherSuite::RSA3072
            | CipherSuite::RSA4096
            | CipherSuite::Ed25519V6
            | CipherSuite::MlDsa65Ed25519
            | CipherSuite::SlhDsaShake128s
            | CipherSuite::SlhDsaShake128f => {
                build_secret_key_hashdata(&self.secret_key.primary_key)
            }
            CipherSuite::Cv25519
            | CipherSuite::EcdhP256
            | CipherSuite::EcdhP384
            | CipherSuite::EcdhP521
            | CipherSuite::Cv25519V6
            | CipherSuite::MlKem768X25519 => {
                build_secret_key_hashdata(&self.secret_key.secret_subkeys[0].key)
            }
        }
    }

    pub fn to_armored_string(&self) -> Result<String> {
        Ok(self.secret_key.to_armored_string(ArmorOptions::default())?)
    }

    pub fn check_pattern(&self, pattern: &HashPattern) -> bool {
        if pattern.is_match(self.secret_key.fingerprint().as_bytes()) {
            return true;
        }

        for subkey in &self.secret_key.secret_subkeys {
            if pattern.is_match(subkey.fingerprint().as_bytes()) {
                return true;
            }
        }

        false
    }

    pub fn log_state(&self) {
        if ARGS.no_secret_key_logging {
            info!("Get a vanity key!");
        } else {
            info!(
                "Get a vanity key: \n{}",
                self.to_armored_string().unwrap_or_default()
            );
        }
        info!(
            "Created at: {} ({})",
            chrono::DateTime::<chrono::Utc>::from(std::time::SystemTime::from(
                self.secret_key.primary_key.created_at()
            ))
            .to_rfc3339_opts(chrono::SecondsFormat::Millis, true),
            self.secret_key.created_at().as_secs(),
        );
        info!(
            "Fingerprint #0: {}",
            hex::encode_upper(self.secret_key.fingerprint().as_bytes())
        );
        for (i, subkey) in self.secret_key.secret_subkeys.iter().enumerate() {
            info!(
                "Fingerprint #{}: {}",
                i + 1,
                hex::encode_upper(subkey.fingerprint().as_bytes())
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::rng;
    use sha2::Digest;

    #[test]
    fn primary_candidate_hashdata_matches_finalized_key() {
        let mut rng = rng();
        let initial_ts = 1_790_000_000u32;
        let hit_ts = 1_785_123_456u32;
        let candidate = VanityCandidate::new(
            CipherSuite::Ed25519,
            "Test <test@example.com>".to_string(),
            initial_ts,
            &mut rng,
        );
        let mut expected_hashdata = candidate.hashdata();
        BigEndian::write_u32(&mut expected_hashdata[4..8], hit_ts);

        let finalized = candidate.finalize(hit_ts, &mut rng);
        assert_eq!(
            build_secret_key_hashdata(&*finalized.secret_key),
            expected_hashdata
        );
        assert_eq!(finalized.secret_key.created_at().as_secs(), hit_ts);
        assert_eq!(finalized.secret_key.secret_subkeys.len(), 1);
        assert!(finalized.to_armored_string().is_ok());
    }

    #[test]
    fn v4_hashdata_generate() {
        let mut rng = rng();
        for keytype in [
            KeyType::Ed25519Legacy,
            KeyType::ECDH(ECCCurve::Curve25519Legacy),
            KeyType::ECDSA(ECCCurve::P256),
            KeyType::Rsa(2048),
        ] {
            let (pp, _sec) = keytype.generate(&mut rng).unwrap();
            let algorithm = keytype.to_alg();
            let ts = 1_790_000_000u32;
            // Our version
            let hashdata = build_v4_hashdata(ts, algorithm, &pp);
            // rPGP version
            let pk = packet::PublicKey::new(
                KeyVersion::V4,
                algorithm,
                Timestamp::from_secs(ts),
                None,
                pp,
            )
            .unwrap();
            assert_eq!(
                &sha1::Sha1::digest(&hashdata)[..],
                pk.fingerprint().as_bytes()
            );
        }
    }

    #[test]
    fn v6_hashdata_generate() {
        let mut rng = rng();
        for keytype in [
            KeyType::Ed25519,
            KeyType::X25519,
            KeyType::ECDSA(ECCCurve::P256),
        ] {
            let (pp, _sec) = keytype.generate(&mut rng).unwrap();
            let algorithm = keytype.to_alg();
            let ts = 1_790_000_000u32;
            // Our version
            let hashdata = build_v6_hashdata(ts, algorithm, &pp);
            // rPGP version
            let pk = packet::PublicKey::new(
                KeyVersion::V6,
                algorithm,
                Timestamp::from_secs(ts),
                None,
                pp,
            )
            .unwrap();
            assert_eq!(
                &sha2::Sha256::digest(&hashdata)[..],
                pk.fingerprint().as_bytes()
            );
        }
    }
}
