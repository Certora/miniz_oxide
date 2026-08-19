//! Verus port of `miniz_oxide/src/inflate/output_buffer.rs`.
//!
//! Verified properties:
//!
//! * **[DEC-OUTBUF-01] `OutputBuffer` cursor discipline** (fvr-properties.md):
//!   for every buffer built by `from_slice_pos_and_max(out, out_pos, out_max)`
//!   with `out_pos <= out.len()`, after every `write_byte` / `write_slice` /
//!   `set_position`: `position <= max <= slice.len()`, `max <= out_pos + out_max`,
//!   and `position` is non-decreasing across the write calls. This discharges
//!   the four hazards named by the property: the unchecked writes at the old
//!   `:46`/`:55`, the unchecked `set_position`, the `bytes_left()` underflow,
//!   and the final adler32 slice `get_ref()[out_pos..position]`.
//!
//! * Frame conditions: every write touches only `[position, position + n)`;
//!   bytes below `position` and at or above `position + n` are preserved
//!   exactly (needed by [DEC-ACCT-01]'s "untouched regions are preserved").
//!
//! * **[DEC-PANIC-02] (precondition side)**: `read_u32_le` requires at least
//!   4 input bytes; `advance` requires the step count to be in bounds. In the
//!   original these are implicit panic conditions guarded at each call site;
//!   here they are machine-checked contracts every caller must discharge.

use vstd::prelude::*;

verus! {

use vstd::bytes::{spec_u32_from_le_bytes, u32_from_le_bytes};

/// A wrapper for the output slice used when decompressing.
///
/// Port note: field visibility is `pub` so the well-formedness predicate can
/// be `open`; the original fields are private.
pub struct OutputBuffer<'a> {
    pub slice: &'a mut [u8],
    pub position: usize,
    pub max: usize,
}

impl<'a> OutputBuffer<'a> {
    /// [DEC-OUTBUF-01]: the cursor discipline invariant.
    pub open spec fn wf(&self) -> bool {
        self.position <= self.max <= self.slice@.len()
    }

    pub open spec fn view(&self) -> Seq<u8> {
        self.slice@
    }

    pub fn from_slice_pos_and_max(
        slice: &'a mut [u8],
        position: usize,
        max_count: usize,
    ) -> (res: OutputBuffer<'a>)
        requires
            position <= old(slice)@.len(),
        ensures
            res.wf(),
            res.position == position,
            res.max == vstd::math::min(
                old(slice)@.len() as int,
                position + max_count,
            ),
            res@ == old(slice)@,
    {
        let slice_len = slice.len();
        let mut max = position.saturating_add(max_count);
        if max > slice_len {
            max = slice_len;
        }
        OutputBuffer { slice, position, max }
    }

    #[inline(always)]
    pub fn position(&self) -> (res: usize)
        ensures
            res == self.position,
    {
        self.position
    }

    /// Port note: the original `set_position` is unchecked; [DEC-OUTBUF-01]
    /// obliges every caller to keep the cursor inside `[position, max]`, so
    /// here that obligation is a machine-checked precondition.
    #[inline(always)]
    pub fn set_position(&mut self, position: usize)
        requires
            old(self).wf(),
            position <= old(self).max,
        ensures
            final(self).wf(),
            final(self).position == position,
            final(self).max == old(self).max,
            final(self)@ == old(self)@,
    {
        self.position = position;
    }

    /// Write a byte to the current position and increment
    ///
    /// The original "Assumes that there is space"; here that assumption is the
    /// checked precondition `position < max`.
    #[inline]
    pub fn write_byte(&mut self, byte: u8)
        requires
            old(self).wf(),
            old(self).position < old(self).max,
        ensures
            final(self).wf(),
            final(self).position == old(self).position + 1,
            final(self).max == old(self).max,
            // the written byte
            final(self)@ == old(self)@.update(old(self).position as int, byte),
    {
        self.slice[self.position] = byte;
        self.position += 1;
    }

    /// Write a slice to the current position and increment
    ///
    /// The original "Assumes that there is space"; here that assumption is the
    /// checked precondition `position + data.len() <= max`.
    #[inline]
    pub fn write_slice(&mut self, data: &[u8])
        requires
            old(self).wf(),
            old(self).position + data@.len() <= old(self).max,
        ensures
            final(self).wf(),
            final(self).position == old(self).position + data@.len(),
            final(self).max == old(self).max,
            // frame: only [position, position + len) is touched
            final(self)@ == old(self)@.subrange(0, old(self).position as int) + data@
                + old(self)@.subrange(
                old(self).position + data@.len(),
                old(self)@.len() as int,
            ),
    {
        let len = data.len();
        self.slice[self.position..self.position + len].copy_from_slice(data);
        self.position += len;
        proof {
            assert(final(self)@ =~= old(self)@.subrange(0, old(self).position as int) + data@
                + old(self)@.subrange(
                old(self).position + data@.len(),
                old(self)@.len() as int,
            ));
        }
    }

    /// [DEC-OUTBUF-01]: `max - position` never underflows, because `wf`
    /// guarantees `position <= max`.
    #[inline]
    pub fn bytes_left(&self) -> (res: usize)
        requires
            self.wf(),
        ensures
            res == self.max - self.position,
    {
        self.max - self.position
    }

    #[inline(always)]
    pub fn get_ref(&self) -> (res: &[u8])
        ensures
            res@ == self@,
    {
        self.slice
    }
}

/// A wrapper for the input slice used when decompressing.
#[derive(Copy, Clone)]
pub struct InputWrapper<'a> {
    pub slice: &'a [u8],
}

impl<'a> InputWrapper<'a> {
    pub open spec fn view(&self) -> Seq<u8> {
        self.slice@
    }

    #[inline(always)]
    pub fn as_slice(&self) -> (res: &[u8])
        ensures
            res@ == self@,
    {
        self.slice
    }

    #[inline(always)]
    pub fn from_slice(slice: &'a [u8]) -> (res: InputWrapper<'a>)
        ensures
            res@ == slice@,
    {
        InputWrapper { slice }
    }

    /// Port note: the original panics when `steps > len`; the precondition
    /// makes that panic impossible.
    #[inline(always)]
    pub fn advance(&mut self, steps: usize)
        requires
            steps <= old(self)@.len(),
        ensures
            final(self)@ == old(self)@.subrange(steps as int, old(self)@.len() as int),
    {
        self.slice = &self.slice[steps..];
    }

    #[inline]
    pub fn read_byte(&mut self) -> (res: Option<u8>)
        ensures
            old(self)@.len() == 0 ==> res is None && final(self)@ == old(self)@,
            old(self)@.len() > 0 ==> res == Some(old(self)@[0]) && final(self)@ == old(
                self,
            )@.subrange(1, old(self)@.len() as int),
    {
        if self.slice.len() == 0 {
            None
        } else {
            let b = self.slice[0];
            self.advance(1);
            Some(b)
        }
    }

    /// **[DEC-PANIC-02]**: the bit-buffer refill helper is only safe with at
    /// least 4 input bytes remaining; that guard is now a machine-checked
    /// precondition rather than a convention at each call site.
    #[inline]
    pub fn read_u32_le(&mut self) -> (res: u32)
        requires
            old(self)@.len() >= 4,
        ensures
            res == spec_u32_from_le_bytes(old(self)@.subrange(0, 4)),
            final(self)@ == old(self)@.subrange(4, old(self)@.len() as int),
    {
        let ret = u32_from_le_bytes(&self.slice[0..4]);
        proof {
            assert(old(self)@.subrange(0, 4) =~= self@.subrange(0, 4));
        }
        self.advance(4);
        ret
    }

    #[inline(always)]
    pub fn bytes_left(&self) -> (res: usize)
        ensures
            res == self@.len(),
    {
        self.slice.len()
    }
}

} // verus!
