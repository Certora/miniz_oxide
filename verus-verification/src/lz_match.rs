//! Verus port of `transfer` / `apply_match` from `miniz_oxide/src/inflate/core.rs`.
//!
//! Verified property: **[DEC-MATCH-01] `apply_match` is only ever called with
//! the space it presumes; `transfer`'s live asserts never fire**
//! (fvr-properties.md). This function was the home of issue #161 (index out of
//! range) and contains six *live* release `assert!`s the crate claims are
//! unreachable. Here they are static proof obligations (Verus `assert`), so
//! the verified port shows they can never fire under the documented
//! preconditions.
//!
//! Proved, under DEC-MATCH-01's preconditions
//! (`out_pos + match_len <= out_slice.len()`, `1 <= dist`, `3 <= match_len <= 258`,
//! `mask == usize::MAX` (non-wrapping, `dist <= out_pos`) or
//! `mask < out_slice.len()` (wrapping)):
//!
//! * **panic-freedom**: no slice access is out of bounds and the original's
//!   live `assert!`s hold (they appear below as statically-discharged
//!   `assert(..)`s at the same positions);
//! * **frame**: only `out_slice[out_pos..out_pos + match_len]` is modified —
//!   `out_slice[..out_pos]` and `out_slice[out_pos + match_len..]` are
//!   byte-identical to their pre-call contents (both modes);
//! * **functional correctness** (non-wrapping mode): the copied bytes have the
//!   RFC 1951 back-reference semantics with periodic extension for
//!   overlapping matches:
//!   `out[out_pos + i] == old_out[out_pos - dist + (i % dist)]` for
//!   `i < match_len`. This is exactly the `resolveLZ77` reference-copy
//!   semantics of the lean-zip verification (`Zip/Spec/LZ77.lean`, and its
//!   `direct_match_implies_modular` bridge lemma).
//!
//! Port deviations (all semantics-preserving, noted inline):
//! * `slice.fill(v)` is replaced by the verified loop `fill_range` (vstd has
//!   no spec for `fill`);
//! * the `match_len == 3` `Cell` trick is replaced by the identical sequence
//!   of interleaved reads/writes the `Cell` code performs, with the
//!   always-true bounds checks discharged statically instead of via `get`;
//! * the non-overlapping bulk copy uses `copy_within` instead of
//!   `split_at_mut` + `copy_from_slice` (same `ptr::copy`-style semantics);
//! * `cmp::min` is written as an `if` (no vstd spec needed);
//! * the `source_pos + match_len` additions need `len + 258 <= usize::MAX` to
//!   be overflow-free — an implicit assumption of the original that becomes a
//!   precondition here.

use vstd::prelude::*;

verus! {

use vstd::arithmetic::div_mod::{
    lemma_small_mod,
    lemma_mod_sub_multiples_vanish,
    lemma_mod_bound,
    lemma_mod_add_multiples_vanish,
};

/// `!0` is all-ones, i.e. `usize::MAX` — the non-wrapping mask.
pub proof fn lemma_usize_not0_is_max()
    ensures
        !0usize == usize::MAX,
{
    if usize::BITS == 32 {
        assert(usize::MAX == 0xFFFF_FFFFusize);
        assert(!0usize == 0xFFFF_FFFFusize) by (bit_vector)
            requires
                usize::BITS == 32,
        ;
    } else {
        assert(usize::BITS == 64);
        assert(usize::MAX as u64 == 0xFFFF_FFFF_FFFF_FFFFu64);
        assert(!0usize as u64 == 0xFFFF_FFFF_FFFF_FFFFu64) by (bit_vector)
            requires
                usize::BITS == 64,
        ;
    }
}

/// `x & usize::MAX == x`.
proof fn lemma_mask_identity(x: usize, m: usize)
    requires
        m == usize::MAX,
    ensures
        x & m == x,
{
    lemma_usize_not0_is_max();
    assert(x & m == x) by (bit_vector)
        requires
            m == !0usize,
    ;
}

/// `x & m <= m` — a masked index never exceeds the mask.
proof fn lemma_mask_bound(x: usize, m: usize)
    ensures
        x & m <= m,
{
    assert(x & m <= m) by (bit_vector);
}

/// The value the `i`-th copied byte of a match must have: `dist` bytes back,
/// with periodic extension for overlapping matches (RFC 1951 §3.2.3; equals
/// lean-zip's `resolveLZ77` reference case `acc[acc.length - dist + (i % dist)]`).
pub open spec fn match_byte(old: Seq<u8>, out_pos: int, dist: int, i: int) -> u8 {
    old[out_pos - dist + (i % dist)]
}

/// Nothing outside `[lo, hi)` has changed.
pub open spec fn preserved_outside(old: Seq<u8>, cur: Seq<u8>, lo: int, hi: int) -> bool {
    &&& cur.len() == old.len()
    &&& forall|j: int| 0 <= j < old.len() && !(lo <= j < hi) ==> cur[j] == old[j]
}

/// The first `k` bytes of the match at `out_pos` have been copied, and
/// nothing else has been touched.
pub open spec fn match_copied(old: Seq<u8>, cur: Seq<u8>, out_pos: int, dist: int, k: int) -> bool {
    &&& preserved_outside(old, cur, out_pos, out_pos + k)
    &&& forall|i: int| 0 <= i < k ==> cur[out_pos + i] == match_byte(old, out_pos, dist, i)
}

/// The central copy lemma: once the first `k` bytes of the match are in
/// place, the *source* byte for position `i <= k` (read at
/// `out_pos - dist + i`, which may lie inside the freshly written region when
/// the match overlaps itself) already holds the value `match_byte` demands.
proof fn lemma_source_byte(old: Seq<u8>, cur: Seq<u8>, out_pos: int, dist: int, k: int, i: int)
    requires
        1 <= dist <= out_pos,
        0 <= k,
        out_pos + k <= old.len(),
        0 <= i,
        i - dist < k,
        out_pos + i - dist < old.len(),
        match_copied(old, cur, out_pos, dist, k),
    ensures
        cur[out_pos - dist + i] == match_byte(old, out_pos, dist, i),
{
    lemma_mod_bound(i, dist);
    if i < dist {
        // source lies strictly before out_pos: untouched, and i % dist == i
        lemma_small_mod(i as nat, dist as nat);
    } else {
        // source lies inside the already-copied region at offset i - dist
        assert(cur[out_pos + (i - dist)] == match_byte(old, out_pos, dist, i - dist));
        lemma_mod_sub_multiples_vanish(i, dist);
        assert((i - dist) % dist == i % dist);
        lemma_mod_bound(i - dist, dist);
    }
}

/// One byte of the match copied sequentially extends `match_copied` by one.
proof fn lemma_copy_byte_step(old: Seq<u8>, cur: Seq<u8>, out_pos: int, dist: int, k: int)
    requires
        1 <= dist <= out_pos,
        0 <= k,
        out_pos + k + 1 <= old.len(),
        match_copied(old, cur, out_pos, dist, k),
    ensures
        match_copied(
            old,
            cur.update(out_pos + k, cur[out_pos - dist + k]),
            out_pos,
            dist,
            k + 1,
        ),
{
    lemma_source_byte(old, cur, out_pos, dist, k, k);
}

/// Verified replacement for `out_slice[start..end].fill(value)` (vstd has no
/// spec for `fill`).
fn fill_range(out_slice: &mut [u8], start: usize, end: usize, value: u8)
    requires
        start <= end,
        end <= old(out_slice)@.len(),
    ensures
        final(out_slice)@.len() == old(out_slice)@.len(),
        forall|j: int| start <= j < end ==> final(out_slice)@[j] == value,
        preserved_outside(old(out_slice)@, final(out_slice)@, start as int, end as int),
{
    let ghost orig = out_slice@;
    let mut i = start;
    while i < end
        invariant
            start <= i <= end,
            end <= out_slice@.len(),
            out_slice@.len() == orig.len(),
            forall|j: int| start <= j < i ==> out_slice@[j] == value,
            preserved_outside(orig, out_slice@, start as int, i as int),
        decreases end - i,
    {
        out_slice[i] = value;
        i += 1;
    }
}

#[inline]
#[verifier::loop_isolation(false)]
pub fn transfer(
    out_slice: &mut [u8],
    source_pos: usize,
    out_pos: usize,
    match_len: usize,
    out_buf_size_mask: usize,
)
    requires
        out_pos + match_len <= old(out_slice)@.len(),
        old(out_slice)@.len() + 258 <= usize::MAX,
        3 <= match_len <= 258,
        source_pos < old(out_slice)@.len(),
        out_buf_size_mask == usize::MAX || out_buf_size_mask < old(out_slice)@.len(),
        out_buf_size_mask == usize::MAX ==> source_pos < out_pos,
    ensures
        final(out_slice)@.len() == old(out_slice)@.len(),
        preserved_outside(
            old(out_slice)@,
            final(out_slice)@,
            out_pos as int,
            out_pos + match_len,
        ),
        out_buf_size_mask == usize::MAX ==> match_copied(
            old(out_slice)@,
            final(out_slice)@,
            out_pos as int,
            out_pos - source_pos,
            match_len as int,
        ),
{
    let ghost orig = out_slice@;
    let ghost out0 = out_pos as int;
    let ghost src0 = source_pos as int;
    let ghost dist = out0 - src0;
    let ghost nonwrap = out_buf_size_mask == usize::MAX;
    proof {
        assert((match_len >> 2) * 4 + (match_len & 3) == match_len) by (bit_vector);
        assert(match_len & 3 < 4) by (bit_vector);
        assert((match_len >> 2) * 4 <= match_len) by (bit_vector);
    }
    let ghost chunked = ((match_len >> 2) * 4) as int;

    let mut source_pos = source_pos;
    let mut out_pos = out_pos;

    // special case that comes up surprisingly often. in the case that `source_pos`
    // is 1 less than `out_pos`, we can say that the entire range will be the same
    // value and optimize this to be a simple `memset`
    let source_diff = if source_pos > out_pos {
        source_pos - out_pos
    } else {
        out_pos - source_pos
    };

    // The last 3 bytes can wrap as those are dealt with separately at the end.
    // Use wrapping_sub rather than saturating for performance reasons here as
    // if source_pos + match_len is < 3 we just want to jump to the end
    // condition anyhow.
    let not_wrapping = (out_buf_size_mask == usize::MAX)
        || ((source_pos + match_len).wrapping_sub(3) < out_slice.len());

    let end_pos = ((match_len >> 2) * 4) + out_pos;
    if not_wrapping && source_diff == 1 && out_pos > source_pos {
        let end = ((match_len >> 2) * 4) + out_pos;
        let init = out_slice[out_pos - 1];
        fill_range(out_slice, out_pos, end, init);
        proof {
            if nonwrap {
                assert(dist == 1);
                assert forall|i: int| 0 <= i < chunked implies out_slice@[out0 + i]
                    == match_byte(orig, out0, 1, i) by {
                    lemma_mod_bound(i, 1);
                    lemma_small_mod(0nat, 1nat);
                    assert(i % 1 == 0);
                }
                assert(match_copied(orig, out_slice@, out0, dist, chunked));
            }
        }
        out_pos = end;
        source_pos = end - 1;
    // if the difference between `source_pos` and `out_pos` is greater than 3,
    // and we are not wrapping, we
    // can do slightly better than the naive case by copying everything at once
    } else if not_wrapping && out_pos > source_pos && (out_pos - source_pos >= 4) {
        let len_sub_3 = out_slice.len().saturating_sub(3);
        let end_pos2 = if end_pos < len_sub_3 {
            end_pos
        } else {
            len_sub_3
        };
        proof {
            assert(out_slice@.len() >= 3);
            assert(len_sub_3 == out_slice@.len() - 3);
        }
        while out_pos < end_pos2
            invariant
                out_slice@.len() == orig.len(),
                orig.len() + 258 <= usize::MAX,
                source_pos == src0 + (out_pos - out0),
                out0 - src0 >= 4,
                out0 <= out_pos,
                out_pos <= out0 + chunked,
                (out_pos - out0) % 4 == 0,
                end_pos2 <= out0 + chunked,
                end_pos2 == out0 + chunked || end_pos2 == orig.len() - 3,
                out0 + match_len <= orig.len(),
                chunked <= match_len,
                preserved_outside(orig, out_slice@, out0, out0 + match_len),
                nonwrap ==> dist >= 4 && dist <= out0 && match_copied(
                    orig,
                    out_slice@,
                    out0,
                    dist,
                    out_pos - out0,
                ),
            decreases end_pos2 + 4 - out_pos,
        {
            let ghost pre = out_slice@;
            let ghost k = out_pos - out0;
            proof {
                // out_pos + 4 <= len: out_pos < end_pos2 and both cases of
                // end_pos2 give out_pos + 4 <= len via the mod-4 alignment.
                if end_pos2 == out0 + chunked {
                    lemma_mod_add_multiples_vanish(k, 4);
                    assert(out_pos + 4 <= out0 + chunked);
                }
            }
            out_slice.copy_within(source_pos..source_pos + 4, out_pos);
            proof {
                if nonwrap {
                    lemma_source_byte(orig, pre, out0, dist, k, k);
                    lemma_source_byte(orig, pre, out0, dist, k, k + 1);
                    lemma_source_byte(orig, pre, out0, dist, k, k + 2);
                    lemma_source_byte(orig, pre, out0, dist, k, k + 3);
                    assert(match_copied(orig, out_slice@, out0, dist, k + 4));
                }
                lemma_mod_add_multiples_vanish(k, 4);
            }
            source_pos += 4;
            out_pos += 4;
        }
        proof {
            // The clamp to len - 3 never cuts a whole 4-byte chunk:
            // if out_pos < out0 + chunked then, by mod-4 alignment,
            // out_pos + 4 <= out0 + chunked <= out0 + match_len <= len,
            // so out_pos <= len - 4 < len - 3 <= end_pos2 — contradicting
            // the loop exit condition.
            if out_pos < out0 + chunked {
                lemma_mod_add_multiples_vanish(out_pos - out0, 4);
                assert(out_pos + 4 <= out0 + chunked);
                assert(false);
            }
            assert(out_pos == out0 + chunked);
        }
    } else {
        let len_sub_3 = out_slice.len().saturating_sub(3);
        let end_pos2 = if end_pos < len_sub_3 {
            end_pos
        } else {
            len_sub_3
        };
        proof {
            assert(out_slice@.len() >= 3);
            assert(len_sub_3 == out_slice@.len() - 3);
        }
        while out_pos < end_pos2
            invariant
                out_slice@.len() == orig.len(),
                orig.len() + 258 <= usize::MAX,
                source_pos == src0 + (out_pos - out0),
                src0 < orig.len(),
                out0 <= out_pos,
                out_pos <= out0 + chunked,
                (out_pos - out0) % 4 == 0,
                end_pos2 <= out0 + chunked,
                end_pos2 == out0 + chunked || end_pos2 == orig.len() - 3,
                out0 + match_len <= orig.len(),
                chunked <= match_len,
                out_buf_size_mask == usize::MAX || out_buf_size_mask < orig.len(),
                preserved_outside(orig, out_slice@, out0, out0 + match_len),
                nonwrap ==> src0 == out0 - dist && 1 <= dist <= out0 && match_copied(
                    orig,
                    out_slice@,
                    out0,
                    dist,
                    out_pos - out0,
                ),
            decreases end_pos2 + 4 - out_pos,
        {
            proof {
                if end_pos2 == out0 + chunked {
                    lemma_mod_add_multiples_vanish(out_pos - out0, 4);
                    assert(out_pos + 4 <= out0 + chunked);
                }
            }
            // Placing these assertions moves some bounds check before the accesses which
            // makes the compiler able to optimize better.
            // (In the original these are *live* release `assert!`s; here they
            // are discharged statically — [DEC-MATCH-01]'s "the live asserts
            // never fire".)
            assert(out_pos + 3 < out_slice@.len());
            proof {
                lemma_mask_bound(source_pos, out_buf_size_mask);
                lemma_mask_bound((source_pos + 1) as usize, out_buf_size_mask);
                lemma_mask_bound((source_pos + 2) as usize, out_buf_size_mask);
                lemma_mask_bound((source_pos + 3) as usize, out_buf_size_mask);
                if nonwrap {
                    lemma_mask_identity(source_pos, out_buf_size_mask);
                    lemma_mask_identity((source_pos + 1) as usize, out_buf_size_mask);
                    lemma_mask_identity((source_pos + 2) as usize, out_buf_size_mask);
                    lemma_mask_identity((source_pos + 3) as usize, out_buf_size_mask);
                }
            }
            assert(((source_pos + 3) as usize) & out_buf_size_mask < out_slice@.len());

            let ghost k = out_pos - out0;
            let ghost s0 = out_slice@;
            let b0 = out_slice[source_pos & out_buf_size_mask];
            out_slice[out_pos] = b0;
            proof {
                if nonwrap {
                    lemma_copy_byte_step(orig, s0, out0, dist, k);
                    assert(out_slice@ =~= s0.update(out0 + k, s0[out0 - dist + k]));
                }
            }
            let ghost s1 = out_slice@;
            let b1 = out_slice[(source_pos + 1) & out_buf_size_mask];
            out_slice[out_pos + 1] = b1;
            proof {
                if nonwrap {
                    lemma_copy_byte_step(orig, s1, out0, dist, k + 1);
                    assert(out_slice@ =~= s1.update(out0 + k + 1, s1[out0 - dist + k + 1]));
                }
            }
            let ghost s2 = out_slice@;
            let b2 = out_slice[(source_pos + 2) & out_buf_size_mask];
            out_slice[out_pos + 2] = b2;
            proof {
                if nonwrap {
                    lemma_copy_byte_step(orig, s2, out0, dist, k + 2);
                    assert(out_slice@ =~= s2.update(out0 + k + 2, s2[out0 - dist + k + 2]));
                }
            }
            let ghost s3 = out_slice@;
            let b3 = out_slice[(source_pos + 3) & out_buf_size_mask];
            out_slice[out_pos + 3] = b3;
            proof {
                if nonwrap {
                    lemma_copy_byte_step(orig, s3, out0, dist, k + 3);
                    assert(out_slice@ =~= s3.update(out0 + k + 3, s3[out0 - dist + k + 3]));
                }
                lemma_mod_add_multiples_vanish(k, 4);
            }
            source_pos += 4;
            out_pos += 4;
        }
        proof {
            if out_pos < out0 + chunked {
                lemma_mod_add_multiples_vanish(out_pos - out0, 4);
                assert(out_pos + 4 <= out0 + chunked);
                assert(false);
            }
            assert(out_pos == out0 + chunked);
        }
    }

    // Remainder: the last (match_len % 4) bytes.
    proof {
        assert(out_pos == out0 + chunked);
        assert(source_pos == src0 + chunked);
        lemma_mask_bound(source_pos, out_buf_size_mask);
        lemma_mask_bound((source_pos + 1) as usize, out_buf_size_mask);
        lemma_mask_bound((source_pos + 2) as usize, out_buf_size_mask);
        if nonwrap {
            lemma_mask_identity(source_pos, out_buf_size_mask);
            lemma_mask_identity((source_pos + 1) as usize, out_buf_size_mask);
            lemma_mask_identity((source_pos + 2) as usize, out_buf_size_mask);
        }
    }
    match match_len & 3 {
        0 => (),
        1 => {
            let ghost s0 = out_slice@;
            let b = out_slice[source_pos & out_buf_size_mask];
            out_slice[out_pos] = b;
            proof {
                if nonwrap {
                    lemma_copy_byte_step(orig, s0, out0, dist, chunked);
                    assert(out_slice@ =~= s0.update(out0 + chunked, s0[out0 - dist + chunked]));
                }
            }
        },
        2 => {
            assert(out_pos + 1 < out_slice@.len());
            assert(((source_pos + 1) as usize) & out_buf_size_mask < out_slice@.len());
            let ghost s0 = out_slice@;
            let b0 = out_slice[source_pos & out_buf_size_mask];
            out_slice[out_pos] = b0;
            proof {
                if nonwrap {
                    lemma_copy_byte_step(orig, s0, out0, dist, chunked);
                    assert(out_slice@ =~= s0.update(out0 + chunked, s0[out0 - dist + chunked]));
                }
            }
            let ghost s1 = out_slice@;
            let b1 = out_slice[(source_pos + 1) & out_buf_size_mask];
            out_slice[out_pos + 1] = b1;
            proof {
                if nonwrap {
                    lemma_copy_byte_step(orig, s1, out0, dist, chunked + 1);
                    assert(out_slice@ =~= s1.update(
                        out0 + chunked + 1,
                        s1[out0 - dist + chunked + 1],
                    ));
                }
            }
        },
        3 => {
            assert(out_pos + 2 < out_slice@.len());
            assert(((source_pos + 2) as usize) & out_buf_size_mask < out_slice@.len());
            let ghost s0 = out_slice@;
            let b0 = out_slice[source_pos & out_buf_size_mask];
            out_slice[out_pos] = b0;
            proof {
                if nonwrap {
                    lemma_copy_byte_step(orig, s0, out0, dist, chunked);
                    assert(out_slice@ =~= s0.update(out0 + chunked, s0[out0 - dist + chunked]));
                }
            }
            let ghost s1 = out_slice@;
            let b1 = out_slice[(source_pos + 1) & out_buf_size_mask];
            out_slice[out_pos + 1] = b1;
            proof {
                if nonwrap {
                    lemma_copy_byte_step(orig, s1, out0, dist, chunked + 1);
                    assert(out_slice@ =~= s1.update(
                        out0 + chunked + 1,
                        s1[out0 - dist + chunked + 1],
                    ));
                }
            }
            let ghost s2 = out_slice@;
            let b2 = out_slice[(source_pos + 2) & out_buf_size_mask];
            out_slice[out_pos + 2] = b2;
            proof {
                if nonwrap {
                    lemma_copy_byte_step(orig, s2, out0, dist, chunked + 2);
                    assert(out_slice@ =~= s2.update(
                        out0 + chunked + 2,
                        s2[out0 - dist + chunked + 2],
                    ));
                }
            }
        },
        _ => {
            proof {
                assert(false);
            }
        },
    }
}

/// Verus port of `apply_match`.
///
/// Presumes that there is at least match_len bytes in output left — here that
/// presumption (and the rest of DEC-MATCH-01's precondition) is machine-checked.
#[inline]
pub fn apply_match(
    out_slice: &mut [u8],
    out_pos: usize,
    dist: usize,
    match_len: usize,
    out_buf_size_mask: usize,
)
    requires
        out_pos + match_len <= old(out_slice)@.len(),
        old(out_slice)@.len() + 258 <= usize::MAX,
        3 <= match_len <= 258,
        1 <= dist,
        out_buf_size_mask == usize::MAX ==> dist <= out_pos,
        out_buf_size_mask != usize::MAX ==> out_buf_size_mask < old(out_slice)@.len(),
    ensures
        final(out_slice)@.len() == old(out_slice)@.len(),
        preserved_outside(
            old(out_slice)@,
            final(out_slice)@,
            out_pos as int,
            out_pos + match_len,
        ),
        out_buf_size_mask == usize::MAX ==> match_copied(
            old(out_slice)@,
            final(out_slice)@,
            out_pos as int,
            dist as int,
            match_len as int,
        ),
{
    let ghost orig = out_slice@;
    let ghost out0 = out_pos as int;
    let ghost nonwrap = out_buf_size_mask == usize::MAX;

    let source_pos = out_pos.wrapping_sub(dist) & out_buf_size_mask;
    proof {
        lemma_mask_bound(out_pos.wrapping_sub(dist), out_buf_size_mask);
        if nonwrap {
            lemma_mask_identity(out_pos.wrapping_sub(dist), out_buf_size_mask);
            assert(source_pos == out_pos - dist);
        }
    }

    if match_len == 3 {
        // Port of the `Cell` block: the original takes shared `Cell` views and
        // interleaves the three reads with the three writes (each `get()`
        // happens at its `set()`); its `get(..)` bounds checks always succeed
        // under DEC-MATCH-01 and are discharged statically here.
        proof {
            lemma_mask_bound((source_pos + 1) as usize, out_buf_size_mask);
            lemma_mask_bound((source_pos + 2) as usize, out_buf_size_mask);
            if nonwrap {
                lemma_mask_identity((source_pos + 1) as usize, out_buf_size_mask);
                lemma_mask_identity((source_pos + 2) as usize, out_buf_size_mask);
            }
        }
        let ghost s0 = out_slice@;
        let a = out_slice[source_pos];
        out_slice[out_pos] = a;
        proof {
            if nonwrap {
                assert(match_copied(orig, s0, out0, dist as int, 0));
                lemma_copy_byte_step(orig, s0, out0, dist as int, 0);
                assert(out_slice@ =~= s0.update(out0, s0[out0 - dist]));
            }
        }
        let ghost s1 = out_slice@;
        let b = out_slice[(source_pos + 1) & out_buf_size_mask];
        out_slice[out_pos + 1] = b;
        proof {
            if nonwrap {
                lemma_copy_byte_step(orig, s1, out0, dist as int, 1);
                assert(out_slice@ =~= s1.update(out0 + 1, s1[out0 - dist + 1]));
            }
        }
        let ghost s2 = out_slice@;
        let c = out_slice[(source_pos + 2) & out_buf_size_mask];
        out_slice[out_pos + 2] = c;
        proof {
            if nonwrap {
                lemma_copy_byte_step(orig, s2, out0, dist as int, 2);
                assert(out_slice@ =~= s2.update(out0 + 2, s2[out0 - dist + 2]));
            }
        }
        return;
    }

    // (The original dispatches to `transfer` directly on non-x86 targets; on
    // x86 it first tries the two bulk paths below. All paths meet the same
    // postcondition, so the verified property is configuration-independent —
    // cf. [CFG-01]'s decode-equivalence clause.)
    if source_pos >= out_pos && (source_pos - out_pos) < match_len {
        transfer(out_slice, source_pos, out_pos, match_len, out_buf_size_mask);
    } else if match_len <= dist && source_pos + match_len < out_slice.len() {
        // Destination and source segments does not intersect and source does not wrap.
        // Port note: the original splits the slice and uses `copy_from_slice`;
        // `copy_within` has identical semantics for disjoint ranges.
        let ghost pre = out_slice@;
        out_slice.copy_within(source_pos..source_pos + match_len, out_pos);
        proof {
            if nonwrap {
                assert forall|i: int| 0 <= i < match_len implies out_slice@[out0 + i]
                    == match_byte(orig, out0, dist as int, i) by {
                    lemma_small_mod(i as nat, dist as nat);
                }
                assert(match_copied(orig, out_slice@, out0, dist as int, match_len as int));
            }
        }
    } else {
        transfer(out_slice, source_pos, out_pos, match_len, out_buf_size_mask);
    }
}

} // verus!
