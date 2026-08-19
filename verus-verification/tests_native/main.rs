//! Native differential tests: the Verus-verified components vs. the real
//! miniz_oxide implementation.
//!
//! * verified `encode_stored` output must decompress with miniz_oxide's real
//!   inflate to the original data;
//! * miniz_oxide's real level-0 (stored) compressor output must decode with
//!   the verified `decode_stored`;
//! * the verified `update_adler32` must agree with the `adler2` crate —
//!   the exact backend `miniz_oxide::shared::update_adler32` delegates to —
//!   across chunkings.

fn test_inputs() -> Vec<Vec<u8>> {
    let mut inputs: Vec<Vec<u8>> = vec![
        vec![],
        b"a".to_vec(),
        b"hello, stored blocks".to_vec(),
        vec![0u8; 0xFFFE],
        vec![7u8; 0xFFFF],
        vec![9u8; 0x10000],
        vec![1u8; 0x1FFFF],
    ];
    // deterministic pseudo-random buffer crossing several block boundaries
    let mut x: u32 = 0x12345678;
    let mut big = Vec::with_capacity(200_000);
    for _ in 0..200_000 {
        x = x.wrapping_mul(1664525).wrapping_add(1013904223);
        big.push((x >> 24) as u8);
    }
    inputs.push(big);
    inputs
}

fn main() {
    let mut checks = 0usize;

    for data in test_inputs() {
        // 1. verified encoder -> real inflate
        let encoded = verus_miniz::stored_block::encode_stored(&data);
        let via_real = miniz_oxide::inflate::decompress_to_vec(&encoded)
            .expect("real inflate rejected verified stored encoding");
        assert_eq!(via_real, data, "real inflate decoded different bytes");
        checks += 1;

        // 2. real level-0 compressor -> verified decoder
        let real_compressed = miniz_oxide::deflate::compress_to_vec(&data, 0);
        let via_verified = verus_miniz::stored_block::decode_stored(&real_compressed)
            .expect("verified decoder rejected real level-0 output");
        assert_eq!(via_verified, data, "verified decoder decoded different bytes");
        checks += 1;

        // 3. adler32 agreement, one-shot and chunked
        let ours = verus_miniz::adler32::adler32(&data);
        let theirs = {
            let mut h = adler2::Adler32::from_checksum(1);
            h.write_slice(&data);
            h.checksum()
        };
        assert_eq!(ours, theirs, "adler32 mismatch (one-shot)");
        checks += 1;

        let mut running = 1u32;
        for chunk in data.chunks(4097) {
            running = verus_miniz::adler32::update_adler32(running, chunk);
        }
        assert_eq!(running, theirs, "adler32 mismatch (chunked)");
        checks += 1;
    }

    println!("all {checks} differential checks passed");
}
