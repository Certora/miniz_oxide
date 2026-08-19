//! Verified RFC 1951 §3.2.4 stored-block codec with a round-trip theorem.
//!
//! miniz_oxide's stored path (`deflate/stored.rs` + `flush_block`'s raw-block
//! arm) emits, per block, once byte-aligned: a header byte (BFINAL bit,
//! BTYPE=00, zero padding), `LEN` as little-endian u16, `NLEN = !LEN`, then
//! `LEN` raw bytes. The decoder (the `RawHeader` states in `inflate/core.rs`)
//! parses the same format and rejects `LEN != !NLEN` (`BadRawLength`).
//!
//! This module gives that wire format an executable Verus encoder and decoder
//! and proves:
//!
//! * **round-trip** (`lemma_stored_roundtrip`): decoding the encoding is the
//!   identity for *every* byte sequence — the stored-block instance of
//!   **[RT-01]**, and the analog of lean-zip's level-0 rung
//!   `inflate_deflateStoredPure`;
//! * **[ENC-STORED-01] (framing clause)**: every emitted block stores
//!   `LEN == number of payload bytes` and `NLEN == !LEN`
//!   (`lemma_block_header`);
//! * **[ENC-SIZE-01] (adopted linear-bound form)**: the encoding satisfies
//!   `|out| <= |data| + 5 * (|data| / 0xFFFF) + 5` (`lemma_stored_size_bound`)
//!   — an explicit witness for the `∃ a, b. |out| <= a·|data| + b` bound that
//!   [DRV-01]'s termination argument needs;
//! * the executable decoder is **total**: malformed input yields `None`,
//!   never a panic — the stored-block slice of [DEC-PANIC-01].

use vstd::prelude::*;

verus! {

/// Maximum payload of one stored block: LEN is a 16-bit field.
pub const MAX_STORED: usize = 0xFFFF;

/// One encoded stored block: header byte, LEN (LE), NLEN (LE), payload.
pub open spec fn spec_stored_block(payload: Seq<u8>, bfinal: bool) -> Seq<u8>
    recommends
        payload.len() <= MAX_STORED,
{
    let len_lo = (payload.len() as usize % 256) as u8;
    let len_hi = (payload.len() as usize / 256) as u8;
    seq![
        if bfinal { 1u8 } else { 0u8 },
        len_lo,
        len_hi,
        !len_lo,
        !len_hi,
    ] + payload
}

/// The full encoding: split `data` into `<= 0xFFFF`-byte blocks, the last one
/// marked BFINAL. (`data.len() <= 0xFFFF` gives a single final block; the
/// empty input gives one empty final block, as deflate requires at least one
/// block.)
pub open spec fn spec_encode_stored(data: Seq<u8>) -> Seq<u8>
    decreases data.len(),
{
    if data.len() <= MAX_STORED {
        spec_stored_block(data, true)
    } else {
        spec_stored_block(data.take(MAX_STORED as int), false) + spec_encode_stored(
            data.skip(MAX_STORED as int),
        )
    }
}

/// Strict stored-block decoder: parses blocks until BFINAL, requires the
/// input to end exactly there, rejects bad NLEN — the checks the `RawHeader`
/// decoder states perform.
pub open spec fn spec_decode_stored(s: Seq<u8>) -> Option<Seq<u8>>
    decreases s.len(),
{
    if s.len() < 5 {
        None
    } else if s[0] != 0 && s[0] != 1 {
        None
    } else if s[3] != !s[1] || s[4] != !s[2] {
        // LEN != !NLEN — the original returns BadRawLength here
        None
    } else {
        let len = s[1] as int + 256 * (s[2] as int);
        if s.len() < 5 + len {
            None
        } else if s[0] == 1 {
            if s.len() == 5 + len {
                Some(s.subrange(5, 5 + len))
            } else {
                None
            }
        } else {
            match spec_decode_stored(s.skip(5 + len)) {
                Some(rest) => Some(s.subrange(5, 5 + len) + rest),
                None => None,
            }
        }
    }
}

/// **[ENC-STORED-01] (framing clause)**: LEN matches the payload byte count
/// and NLEN is its complement, per block.
pub proof fn lemma_block_header(payload: Seq<u8>, bfinal: bool)
    requires
        payload.len() <= MAX_STORED,
    ensures
        ({
            let b = spec_stored_block(payload, bfinal);
            &&& b.len() == 5 + payload.len()
            &&& b[0] == (if bfinal { 1u8 } else { 0u8 })
            &&& b[3] == !b[1]
            &&& b[4] == !b[2]
            &&& b[1] as int + 256 * (b[2] as int) == payload.len()
            &&& b.subrange(5, 5 + payload.len() as int) =~= payload
        }),
{
    let n = payload.len() as usize;
    assert(n <= 0xFFFF ==> (n % 256) + 256 * (n / 256) == n && n % 256 < 256 && n / 256 < 256)
        by (bit_vector);
}

/// **[RT-01] for stored blocks**: decoding the encoding is the identity.
pub proof fn lemma_stored_roundtrip(data: Seq<u8>)
    ensures
        spec_decode_stored(spec_encode_stored(data)) == Some(data),
    decreases data.len(),
{
    if data.len() <= MAX_STORED {
        lemma_block_header(data, true);
        let s = spec_encode_stored(data);
        assert(s.len() == 5 + data.len());
        assert(s.subrange(5, 5 + data.len() as int) =~= data);
    } else {
        let head = data.take(MAX_STORED as int);
        let tail = data.skip(MAX_STORED as int);
        lemma_stored_roundtrip(tail);
        lemma_block_header(head, false);
        let block = spec_stored_block(head, false);
        let s = spec_encode_stored(data);
        let rest = spec_encode_stored(tail);
        assert(s =~= block + rest);
        assert(s[0] == 0);
        assert(s[1] == block[1] && s[2] == block[2] && s[3] == block[3] && s[4] == block[4]);
        assert(rest.len() >= 5);
        assert(s.len() > 5 + MAX_STORED);
        // the parser consumes the head block and recurses on exactly `rest`
        assert(s.skip(5 + MAX_STORED as int) =~= rest);
        assert(s.subrange(5, 5 + MAX_STORED as int) =~= head);
        assert(spec_decode_stored(s) == Some(head + tail));
        assert(head + tail =~= data);
    }
}

/// **[ENC-SIZE-01] (adopted form) witness**: the stored encoding is linearly
/// bounded — `a = 1 + 5/0xFFFF`, `b = 5` in the `a·len + b` shape.
pub proof fn lemma_stored_size_bound(data: Seq<u8>)
    ensures
        spec_encode_stored(data).len() <= data.len() + 5 * (data.len() / (MAX_STORED as nat)) + 5,
    decreases data.len(),
{
    if data.len() <= MAX_STORED {
    } else {
        let tail = data.skip(MAX_STORED as int);
        lemma_stored_size_bound(tail);
        assert(tail.len() == data.len() - MAX_STORED);
        assert((tail.len() as int + MAX_STORED as int) / (MAX_STORED as int) == tail.len() as int
            / (MAX_STORED as int) + 1) by {
            vstd::arithmetic::div_mod::lemma_hoist_over_denominator(
                tail.len() as int,
                1,
                MAX_STORED as nat,
            );
        };
    }
}

/// Executable encoder, proved equal to `spec_encode_stored`.
#[verifier::loop_isolation(false)]
pub fn encode_stored(data: &[u8]) -> (out: Vec<u8>)
    ensures
        out@ == spec_encode_stored(data@),
{
    let mut out: Vec<u8> = Vec::new();
    let mut pos: usize = 0;
    proof {
        assert(data@.skip(0) =~= data@);
        assert(Seq::<u8>::empty() + spec_encode_stored(data@) =~= spec_encode_stored(data@));
    }
    loop
        invariant
            pos <= data@.len(),
            out@ + spec_encode_stored(data@.skip(pos as int)) =~= spec_encode_stored(data@),
        decreases data@.len() - pos,
    {
        let remaining = data.len() - pos;
        let ghost rest = data@.skip(pos as int);
        let ghost out0 = out@;
        if remaining <= MAX_STORED {
            let chunk_len = remaining;
            proof {
                assert(chunk_len % 256 < 256 && chunk_len / 256 < 256 && chunk_len <= 0xFFFF
                    ==> true) by (bit_vector);
            }
            out.push(1u8);
            let lo = (chunk_len % 256) as u8;
            let hi = (chunk_len / 256) as u8;
            out.push(lo);
            out.push(hi);
            out.push(!lo);
            out.push(!hi);
            let mut i: usize = 0;
            while i < chunk_len
                invariant
                    i <= chunk_len,
                    pos + chunk_len == data@.len(),
                    out@ =~= out0 + seq![1u8, lo, hi, !lo, !hi] + data@.subrange(
                        pos as int,
                        pos + i,
                    ),
                decreases chunk_len - i,
            {
                let b = data[pos + i];
                out.push(b);
                i += 1;
                proof {
                    assert(out@ =~= out0 + seq![1u8, lo, hi, !lo, !hi] + data@.subrange(
                        pos as int,
                        pos + i,
                    ));
                }
            }
            proof {
                assert(rest.len() == chunk_len);
                assert(lo == (rest.len() as usize % 256) as u8);
                assert(hi == (rest.len() as usize / 256) as u8);
                assert(data@.subrange(pos as int, pos + chunk_len) =~= rest);
                assert(out@ =~= out0 + spec_stored_block(rest, true));
                assert(spec_encode_stored(rest) == spec_stored_block(rest, true));
                assert(out@ =~= spec_encode_stored(data@));
            }
            return out;
        } else {
            out.push(0u8);
            out.push(255u8);
            out.push(255u8);
            out.push(0u8);
            out.push(0u8);
            let mut i: usize = 0;
            while i < MAX_STORED
                invariant
                    i <= MAX_STORED,
                    pos + MAX_STORED < data@.len(),
                    out@ =~= out0 + seq![0u8, 255u8, 255u8, 0u8, 0u8] + data@.subrange(
                        pos as int,
                        pos + i,
                    ),
                decreases MAX_STORED - i,
            {
                let b = data[pos + i];
                out.push(b);
                i += 1;
                proof {
                    assert(out@ =~= out0 + seq![0u8, 255u8, 255u8, 0u8, 0u8] + data@.subrange(
                        pos as int,
                        pos + i,
                    ));
                }
            }
            proof {
                let head = rest.take(MAX_STORED as int);
                assert(head.len() == MAX_STORED);
                assert((0xFFFFusize % 256) as u8 == 255u8 && (0xFFFFusize / 256) as u8 == 255u8)
                    by (bit_vector);
                assert(!255u8 == 0u8) by (bit_vector);
                assert(data@.subrange(pos as int, pos + MAX_STORED) =~= head);
                assert(out@ =~= out0 + spec_stored_block(head, false));
                assert(spec_encode_stored(rest) == spec_stored_block(head, false)
                    + spec_encode_stored(rest.skip(MAX_STORED as int)));
                assert(rest.skip(MAX_STORED as int) =~= data@.skip(pos + MAX_STORED));
                assert(out@ + spec_encode_stored(data@.skip(pos + MAX_STORED)) =~=
                    spec_encode_stored(data@));
            }
            pos += MAX_STORED;
        }
    }
}

/// Executable decoder, proved equal to `spec_decode_stored`. Total: malformed
/// input yields `None`, never a panic.
#[verifier::loop_isolation(false)]
pub fn decode_stored(s: &[u8]) -> (res: Option<Vec<u8>>)
    ensures
        match res {
            Some(v) => spec_decode_stored(s@) == Some(v@),
            None => spec_decode_stored(s@) is None,
        },
{
    let mut out: Vec<u8> = Vec::new();
    let mut pos: usize = 0;
    proof {
        assert(s@.skip(0) =~= s@);
        match spec_decode_stored(s@) {
            Some(y) => {
                assert(Seq::<u8>::empty() + y =~= y);
            },
            None => {},
        }
    }
    loop
        invariant
            pos <= s@.len(),
            match spec_decode_stored(s@.skip(pos as int)) {
                Some(y) => spec_decode_stored(s@) == Some(out@ + y),
                None => spec_decode_stored(s@) is None,
            },
        decreases s@.len() - pos,
    {
        let ghost rem = s@.skip(pos as int);
        if s.len() - pos < 5 {
            return None;
        }
        let hdr = s[pos];
        let lo = s[pos + 1];
        let hi = s[pos + 2];
        let nlo = s[pos + 3];
        let nhi = s[pos + 4];
        proof {
            assert(rem[0] == hdr && rem[1] == lo && rem[2] == hi && rem[3] == nlo && rem[4] == nhi);
        }
        if hdr != 0 && hdr != 1 {
            return None;
        }
        if nlo != !lo || nhi != !hi {
            return None;
        }
        let len: usize = lo as usize + 256 * (hi as usize);
        if s.len() - pos < 5 + len {
            return None;
        }
        let ghost out0 = out@;
        let mut i: usize = 0;
        while i < len
            invariant
                i <= len,
                pos + 5 + len <= s@.len(),
                out@ =~= out0 + s@.subrange(pos + 5, pos + 5 + i),
            decreases len - i,
        {
            let b = s[pos + 5 + i];
            out.push(b);
            i += 1;
            proof {
                assert(out@ =~= out0 + s@.subrange(pos + 5, pos + 5 + i));
            }
        }
        proof {
            assert(s@.subrange(pos + 5, pos + 5 + len) =~= rem.subrange(5, 5 + len));
        }
        if hdr == 1 {
            if s.len() - pos == 5 + len {
                proof {
                    assert(spec_decode_stored(rem) == Some(rem.subrange(5, 5 + len)));
                    assert(out@ =~= out0 + rem.subrange(5, 5 + len));
                }
                return Some(out);
            } else {
                proof {
                    assert(spec_decode_stored(rem) is None);
                }
                return None;
            }
        } else {
            proof {
                assert(rem.skip(5 + len) =~= s@.skip(pos + 5 + len));
                let payload = rem.subrange(5, 5 + len as int);
                match spec_decode_stored(rem.skip(5 + len)) {
                    Some(y2) => {
                        assert(spec_decode_stored(rem) == Some(payload + y2));
                        assert((out0 + payload) + y2 =~= out0 + (payload + y2));
                        assert(out@ =~= out0 + payload);
                    },
                    None => {
                        assert(spec_decode_stored(rem) is None);
                    },
                }
            }
            pos += 5 + len;
        }
    }
}

} // verus!
