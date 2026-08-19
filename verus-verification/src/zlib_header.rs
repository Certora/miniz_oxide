//! Verus port of `miniz_oxide/src/deflate/zlib.rs`.
//!
//! Verified property: **[ENC-HEADER-01] The emitted zlib header is valid per RFC 1950**
//! (fvr-properties.md): for every level and window_bits, the two header bytes
//! `(cmf, flg)` satisfy
//!   * `(cmf*256 + flg) % 31 == 0`   (FCHECK, RFC 1950 §2.2)
//!   * `cmf & 0x0F == 8`             (CM = deflate)
//!   * `(cmf >> 4) <= 7`             (CINFO <= 7, window <= 32 KiB)
//!   * `flg & 0x20 == 0`             (FDICT clear)

use vstd::prelude::*;

verus! {

use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_basic};

/// The 16-bit value consisting of CMF and FLG must be divisible by this to be valid.
pub const FCHECK_DIVISOR: u8 = 31;

pub const DEFAULT_CM: u8 = 8;

/// RFC 1950 §2.2 validity of a zlib header, exactly as stated by ENC-HEADER-01.
pub open spec fn spec_zlib_header_valid(cmf: u8, flg: u8) -> bool {
    &&& ((cmf as int) * 256 + (flg as int)) % 31 == 0
    &&& cmf & 0x0F == 8
    &&& (cmf >> 4) <= 7
    &&& flg & 0x20 == 0
}

/// Generate FCHECK from CMF and FLG so that they are correct according to the
/// specification, i.e (CMF*256 + FLG) % 31 == 0.
///
/// Port note: the original computes `rem` from the *unmasked* `flg`, so the
/// doc claim that "any existing FCHECK bits are ignored" only holds when the
/// low bits are already clear. Every caller passes `flg = level << 6`, so we
/// require `flg & 0x3f == 0` (bits 0-5 clear: no FCHECK bits, FDICT clear).
fn add_fcheck(cmf: u8, flg: u8) -> (res: u8)
    requires
        flg & 0x3f == 0,
    ensures
        ((cmf as int) * 256 + (res as int)) % 31 == 0,
        res & 0x20 == 0,
        res & 0xc0 == flg & 0xc0,
{
    let rem = ((cmf as usize) * 256 + (flg as usize)) % (FCHECK_DIVISOR as usize);

    // Clear existing FCHECK if any
    let flg2 = flg & 0b11100000;

    proof {
        // With bits 0-5 clear, masking to the top three bits is the identity.
        assert(flg & 0x3f == 0 ==> flg & 0xe0 == flg) by (bit_vector);
        let x = (cmf as int) * 256 + (flg as int);
        lemma_fundamental_div_mod(x, 31);
        // x == 31 * (x / 31) + x % 31, hence x - rem + 31 == 31 * (x / 31 + 1)
        lemma_mod_multiples_basic(x / 31 + 1, 31);
    }

    // Casting is safe as rem can't overflow since it is a value mod 31
    // We can simply add the value to flg as (31 - rem) will never be above 2^5
    proof {
        assert(rem < 31);
        assert(flg & 0x3f == 0 ==> (flg & 0xe0) <= 0xc0) by (bit_vector);
    }
    let res = flg2 + (FCHECK_DIVISOR - rem as u8);

    proof {
        let d = (FCHECK_DIVISOR - rem as u8) as u8;
        // flg2 has bits 0-5 clear and d < 32, so the addition touches neither
        // bit 5 (FDICT) nor bits 6-7 (FLEVEL).
        assert(flg & 0x3f == 0 && d < 32 ==> ((flg + d) as u8) & 0x20 == 0) by (bit_vector);
        assert(flg & 0x3f == 0 && d < 32 ==> ((flg + d) as u8) & 0xc0 == flg & 0xc0)
            by (bit_vector);
    }

    res
}

/// Get the zlib header for the level using the given window size and no
/// dictionary.
fn header_from_level(level: u8, window_bits: u8) -> (res: [u8; 2])
    requires
        level <= 3,
        window_bits <= 15,
    ensures
        spec_zlib_header_valid(res[0], res[1]),
{
    // bits 0 to 3 compression method (always 8)
    // bits 4 to 7, log 2 of window size - 7
    let wb = if window_bits > 8 { window_bits - 8 } else { 0 };
    let cmf = DEFAULT_CM | (wb << 4);
    proof {
        assert(wb <= 7 ==> (8u8 | (wb << 4)) & 0x0f == 8) by (bit_vector);
        assert(wb <= 7 ==> ((8u8 | (wb << 4)) >> 4) <= 7) by (bit_vector);
        let l = level;
        assert(l <= 3 ==> ((l << 6) as u8) & 0x3f == 0) by (bit_vector);
    }
    let flg = add_fcheck(cmf, level << 6);
    proof {
        let f = flg;
        // res & 0xc0 == (level << 6) & 0xc0 and res & 0x20 == 0 give FDICT clear.
        assert(f & 0x20 == 0 ==> f & 0x20 == 0) by (bit_vector);
    }
    [cmf, flg]
}

/// The number of probes for each compression level (port of deflate::core::NUM_PROBES).
pub const NUM_PROBES: [u16; 11] = [0, 1, 6, 32, 16, 32, 128, 256, 512, 768, 1500];

pub const MAX_PROBES_MASK: u32 = 0xFFF;

pub const TDEFL_GREEDY_PARSING_FLAG: u32 = 0x4000;

pub const TDEFL_RLE_MATCHES: u32 = 0x10000;

const fn zlib_level_from_flags(flags: u32) -> (res: u8)
    ensures
        res <= 3,
{
    let num_probes = flags & MAX_PROBES_MASK;
    if (flags & TDEFL_GREEDY_PARSING_FLAG != 0) || (flags & TDEFL_RLE_MATCHES != 0) {
        if num_probes <= 1 {
            0
        } else {
            1
        }
    } else if num_probes >= NUM_PROBES[9] as u32 {
        3
    } else {
        2
    }
}

/// Create a zlib header from the given compression flags.
/// Only level is considered.
///
/// **[ENC-HEADER-01]**: for *every* `flags` value and every `window_bits <= 15`
/// the emitted header is valid per RFC 1950 §2.2.
pub fn header_from_flags(flags: u32, window_bits: u8) -> (res: [u8; 2])
    requires
        window_bits <= 15,
    ensures
        spec_zlib_header_valid(res[0], res[1]),
{
    let level = zlib_level_from_flags(flags);
    header_from_level(level, window_bits)
}

} // verus!
