//! Verus port of the decoder's bit reservoir operations
//! (`fill_bit_buffer` and the `get_bits!` / `skip_bits!` / `read_bits!`
//! macro bodies from `miniz_oxide/src/inflate/core.rs`, 64-bit variant).
//!
//! Verified property: **[DEC-BITBUF-01] Decoder bit reservoir is normalized
//! at every public exit** (fvr-properties.md): at every point,
//! `num_bits < 64` and `bit_buf >> num_bits == 0`. Here the invariant is the
//! `wf` predicate, proved preserved by every reservoir operation, so it holds
//! at every exit of any code built from these operations.
//!
//! Also proved (`lemma_writeback_mask_noop`): under the invariant, the
//! defensive write-back mask `r.bit_buf &= (1 << r.num_bits) - 1`
//! (`inflate/core.rs:2061`) is a no-op *and* its shift cannot overflow —
//! which is DEC-BITBUF-01's rationale: were `num_bits >= 64` reachable, that
//! shift would overflow and stale high bits would corrupt `undo_bytes`'
//! `num_bits >> 3` byte accounting on resumption.
//!
//! Also proved: **[DEC-PANIC-02] (64-bit instance)** — `fill_bit_buffer`
//! requires ≥ 4 input bytes (inherited from `read_u32_le`'s contract) and
//! guarantees `num_bits <= 61` afterwards, i.e. the reservoir never holds
//! more than 61 live bits, matching the property's `l.num_bits <= 61` bound.

use vstd::prelude::*;

verus! {

use crate::output_buffer::InputWrapper;
use vstd::bytes::spec_u32_from_le_bytes;

/// 64-bit `BitBuffer` variant (`target_pointer_width = "64"`).
pub type BitBuffer = u64;

/// The reservoir slice of `LocalVars`.
pub struct BitReservoir {
    pub bit_buf: BitBuffer,
    pub num_bits: u32,
}

impl BitReservoir {
    /// **[DEC-BITBUF-01]**: the normalization invariant. `num_bits <= 61`
    /// is the tight bound the 64-bit refill maintains (`< 30` guard + 32);
    /// it implies the property's `num_bits < 64`.
    pub open spec fn wf(&self) -> bool {
        &&& self.num_bits <= 61
        &&& (self.bit_buf >> (self.num_bits as u64)) == 0
    }

    pub fn new() -> (res: BitReservoir)
        ensures
            res.wf(),
            res.bit_buf == 0,
            res.num_bits == 0,
    {
        proof {
            assert(0u64 >> 0u64 == 0u64) by (bit_vector);
        }
        BitReservoir { bit_buf: 0, num_bits: 0 }
    }
}

/// Ensure that there is data in the bit buffer.
///
/// On 64-bit platform, we use a 64-bit value so this will
/// result in there being at least 32 bits in the bit buffer.
/// This function assumes that there is at least 4 bytes left in the input buffer
/// — here a machine-checked precondition ([DEC-PANIC-02]).
#[inline(always)]
pub fn fill_bit_buffer(l: &mut BitReservoir, in_iter: &mut InputWrapper)
    requires
        old(l).wf(),
        old(in_iter)@.len() >= 4,
    ensures
        final(l).wf(),
        // At least 30 bits are now available. (The original's doc comment
        // says "at least 32", but that is not what the code guarantees: with
        // `num_bits` at 30 or 31 the `< 30` guard skips the refill. 30 is
        // still enough for the longest single decode step — 15-bit code +
        // 13-bit distance extra — and the verifier rejects the stronger
        // claim, which is why this postcondition says 30.)
        final(l).num_bits >= 30,
        // existing buffered bits are preserved...
        final(l).bit_buf & (((1u64 << (old(l).num_bits as u64)) - 1) as u64) == old(l).bit_buf,
        // ...and the next 4 input bytes land above them (when consumed)
        old(l).num_bits < 30 ==> final(l).num_bits == old(l).num_bits + 32 && final(l).bit_buf
            == old(l).bit_buf | ((spec_u32_from_le_bytes(old(in_iter)@.subrange(0, 4)) as u64) << (
        old(l).num_bits as u64)) && final(in_iter)@ == old(in_iter)@.subrange(
            4,
            old(in_iter)@.len() as int,
        ),
        old(l).num_bits >= 30 ==> *final(l) == *old(l) && final(in_iter)@ == old(in_iter)@,
{
    // Read four bytes into the buffer at once.
    if l.num_bits < 30 {
        let bytes = in_iter.read_u32_le();
        let ghost b = l.bit_buf;
        let ghost n = l.num_bits;
        l.bit_buf |= (bytes as BitBuffer) << l.num_bits;
        l.num_bits += 32;
        proof {
            let v = bytes as u64;
            assert(n < 30 && (b >> (n as u64)) == 0 && v < 0x1_0000_0000 ==> ((b | (v << (
            n as u64))) >> (((n + 32) as u32) as u64)) == 0) by (bit_vector);
            assert(n < 30 && (b >> (n as u64)) == 0 ==> (b | (v << (n as u64))) & (((1u64 << (
            n as u64)) - 1) as u64) == b) by (bit_vector);
        }
    } else {
        proof {
            let b = l.bit_buf;
            let n = l.num_bits;
            assert(n <= 61 && (b >> (n as u64)) == 0 ==> b & (((1u64 << (n as u64)) - 1) as u64)
                == b) by (bit_vector);
        }
    }
}

/// The body of the `get_bits!` / `read_bits!` macros: extract the low
/// `amount` bits and drop them from the reservoir.
#[inline(always)]
pub fn get_bits(l: &mut BitReservoir, amount: u32) -> (res: BitBuffer)
    requires
        old(l).wf(),
        amount <= old(l).num_bits,
    ensures
        final(l).wf(),
        // the extracted bits are the low `amount` bits
        res == old(l).bit_buf & (((1u64 << (amount as u64)) - 1) as u64),
        // the reservoir drops exactly those bits
        final(l).bit_buf == old(l).bit_buf >> (amount as u64),
        final(l).num_bits == old(l).num_bits - amount,
{
    proof {
        let a = amount;
        assert(a <= 61 ==> (1u64 << (a as u64)) >= 1) by (bit_vector);
    }
    let bits = l.bit_buf & ((1u64 << (amount as u64)) - 1);
    let ghost b = l.bit_buf;
    let ghost n = l.num_bits;
    l.bit_buf >>= amount as u64;
    l.num_bits -= amount;
    proof {
        let a = amount;
        // normalization is preserved: (b >> a) >> (n - a) == 0
        assert(a <= n && n <= 61 && (b >> (n as u64)) == 0 ==> ((b >> (a as u64)) >> (((n
            - a) as u32) as u64)) == 0) by (bit_vector);
    }
    bits
}

/// Under [DEC-BITBUF-01], the defensive write-back mask at
/// `inflate/core.rs:2061` (`r.bit_buf &= (1 << r.num_bits) - 1`) is a no-op,
/// and — because `num_bits < 64` — its shift cannot overflow.
pub proof fn lemma_writeback_mask_noop(l: BitReservoir)
    requires
        l.wf(),
    ensures
        l.num_bits < 64,
        l.bit_buf & (((1u64 << (l.num_bits as u64)) - 1) as u64) == l.bit_buf,
{
    let b = l.bit_buf;
    let n = l.num_bits;
    assert(n <= 61 && (b >> (n as u64)) == 0 ==> b & (((1u64 << (n as u64)) - 1) as u64) == b)
        by (bit_vector);
}

} // verus!
