//! Verified adler32 (RFC 1950 §8) implementation.
//!
//! miniz_oxide delegates adler32 to the external `adler2` / `simd-adler32`
//! crates, whose correctness the property catalog lists as *out of scope* but
//! *assumed* (see [DEC-ADLER-01]'s assumptions). This module discharges that
//! assumption for a reference implementation: an executable checksum update
//! function proved equal to the RFC 1950 mathematical definition
//!
//!   A = (1 + d_1 + ... + d_n) mod 65521
//!   B = (sum of intermediate A values) mod 65521
//!   adler32 = B * 65536 + A
//!
//! `update_adler32` is resumable exactly like `shared::update_adler32`: it
//! takes the packed running checksum and a chunk, so [DEC-ADLER-01]'s
//! chunking-independence follows from the spec being defined over the
//! concatenated byte sequence.

use vstd::prelude::*;

verus! {

pub const MZ_ADLER32_INIT: u32 = 1;

/// The adler32 modulus: the largest prime below 2^16.
pub const ADLER_MOD: u32 = 65521;

/// The low ("A") component after absorbing `data`, starting from `a0`.
pub open spec fn spec_adler_a(a0: int, data: Seq<u8>) -> int
    decreases data.len(),
{
    if data.len() == 0 {
        a0
    } else {
        (spec_adler_a(a0, data.drop_last()) + data.last()) % 65521
    }
}

/// The high ("B") component after absorbing `data`, starting from `(a0, b0)`.
pub open spec fn spec_adler_b(a0: int, b0: int, data: Seq<u8>) -> int
    decreases data.len(),
{
    if data.len() == 0 {
        b0
    } else {
        (spec_adler_b(a0, b0, data.drop_last()) + spec_adler_a(a0, data)) % 65521
    }
}

/// The packed 32-bit checksum after absorbing `data` into running checksum
/// `adler` (with `adler`'s components already reduced mod 65521).
pub open spec fn spec_update_adler32(adler: u32, data: Seq<u8>) -> int {
    spec_adler_b((adler & 0xffff) as int, (adler >> 16) as int, data) * 0x10000
        + spec_adler_a((adler & 0xffff) as int, data)
}

/// The RFC 1950 adler32 of a byte sequence.
pub open spec fn spec_adler32(data: Seq<u8>) -> int {
    spec_update_adler32(MZ_ADLER32_INIT, data)
}

/// A running adler32 checksum is well-formed when both halves are reduced.
pub open spec fn adler_wf(adler: u32) -> bool {
    &&& (adler & 0xffff) < 65521
    &&& (adler >> 16) < 65521
}

/// Verified equivalent of `shared::update_adler32`.
pub fn update_adler32(adler: u32, data: &[u8]) -> (res: u32)
    requires
        adler_wf(adler),
    ensures
        res as int == spec_update_adler32(adler, data@),
        adler_wf(res),
{
    let ghost a0 = (adler & 0xffff) as int;
    let ghost b0 = (adler >> 16) as int;
    let mut a: u32 = adler & 0xffff;
    let mut b: u32 = adler >> 16;
    let len = data.len();
    proof {
        assert(data@.subrange(0, 0) =~= Seq::<u8>::empty());
    }
    for i in 0..len
        invariant
            len == data@.len(),
            a == spec_adler_a(a0, data@.subrange(0, i as int)),
            b == spec_adler_b(a0, b0, data@.subrange(0, i as int)),
            a < 65521,
            b < 65521,
    {
        a = (a + data[i] as u32) % ADLER_MOD;
        b = (b + a) % ADLER_MOD;
        proof {
            let pre = data@.subrange(0, i as int);
            let cur = data@.subrange(0, i + 1);
            assert(cur.drop_last() =~= pre);
            assert(cur.last() == data@[i as int]);
        }
    }
    proof {
        assert(data@.subrange(0, len as int) =~= data@);
        let bb = b;
        let aa = a;
        assert(bb < 65521 && aa < 65521 ==> ((bb << 16) | aa) == bb * 0x10000 + aa)
            by (bit_vector);
        assert(bb < 65521 && aa < 65521 ==> (((bb << 16) | aa) & 0xffff) == aa)
            by (bit_vector);
        assert(bb < 65521 && aa < 65521 ==> (((bb << 16) | aa) >> 16) == bb)
            by (bit_vector);
    }
    (b << 16) | a
}

/// Convenience: the one-shot adler32 of a buffer.
pub fn adler32(data: &[u8]) -> (res: u32)
    ensures
        res as int == spec_adler32(data@),
{
    proof {
        assert(MZ_ADLER32_INIT & 0xffff == 1) by (bit_vector);
        assert(MZ_ADLER32_INIT >> 16 == 0) by (bit_vector);
    }
    update_adler32(MZ_ADLER32_INIT, data)
}

/// [DEC-ADLER-01] chunking-independence, spec level: absorbing `d1 + d2` is
/// the same as absorbing `d1` and then `d2`. With `update_adler32`'s
/// postcondition this transfers to the executable function.
pub proof fn lemma_adler_a_concat(a0: int, d1: Seq<u8>, d2: Seq<u8>)
    ensures
        spec_adler_a(a0, d1 + d2) == spec_adler_a(spec_adler_a(a0, d1), d2),
    decreases d2.len(),
{
    if d2.len() == 0 {
        assert(d1 + d2 =~= d1);
    } else {
        lemma_adler_a_concat(a0, d1, d2.drop_last());
        assert((d1 + d2).drop_last() =~= d1 + d2.drop_last());
        assert((d1 + d2).last() == d2.last());
    }
}

pub proof fn lemma_adler_b_concat(a0: int, b0: int, d1: Seq<u8>, d2: Seq<u8>)
    ensures
        spec_adler_b(a0, b0, d1 + d2) == spec_adler_b(
            spec_adler_a(a0, d1),
            spec_adler_b(a0, b0, d1),
            d2,
        ),
    decreases d2.len(),
{
    if d2.len() == 0 {
        assert(d1 + d2 =~= d1);
    } else {
        lemma_adler_b_concat(a0, b0, d1, d2.drop_last());
        lemma_adler_a_concat(a0, d1, d2);
        assert((d1 + d2).drop_last() =~= d1 + d2.drop_last());
        assert((d1 + d2).last() == d2.last());
    }
}

} // verus!
