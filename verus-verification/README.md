# Verus verification of miniz_oxide components

This crate formally verifies core components of the `miniz_oxide`
DEFLATE/zlib implementation using [Verus](https://github.com/verus-lang/verus)
(verified against Verus `0.2026.08.18.2e33f3c`, toolchain `1.97.1`).

The properties come from two sources:

* **[`fvr-properties.md`](fvr-properties.md)** — the machine-generated
  property catalog produced for this repo at commit `fed739a` (property IDs
  like `[DEC-MATCH-01]` below refer to it);
* **the lean-zip verification** (`~/research/lean-zip`), a fully verified Lean
  4 DEFLATE codec, whose spec shapes this crate reuses — in particular the
  `resolveLZ77` periodic-extension semantics for overlapping back-references
  and the "verified round-trip rung per compression level" structure.

Every module is a faithful port of the corresponding miniz_oxide source with
specifications added; deviations are semantics-preserving and documented at
the top of each file. **All 93 verification conditions pass with 0 errors**,
and a native differential test binary cross-checks the verified code against
the real miniz_oxide (32/32 checks pass).

## What is proved

| Module | Property IDs | Theorem(s) |
|---|---|---|
| `zlib_header.rs` (port of `deflate/zlib.rs`) | **ENC-HEADER-01** | For every `flags` value and `window_bits <= 15`, the emitted zlib header satisfies RFC 1950 §2.2: `(CMF*256 + FLG) % 31 == 0`, `CM == 8`, `CINFO <= 7`, FDICT clear. Also surfaced: `add_fcheck` ignores existing FCHECK bits only when they are already zero (its doc comment overstates; all callers satisfy the precondition). |
| `output_buffer.rs` (port of `inflate/output_buffer.rs`) | **DEC-OUTBUF-01**, **DEC-PANIC-02** (precondition side), feeds **DEC-ACCT-01** | Cursor discipline `position <= max <= slice.len()` established by the constructor and preserved by every operation; `bytes_left` cannot underflow; every write stays inside `[position, position + n)` with the exact frame condition (bytes outside are preserved); `read_u32_le` requires ≥ 4 input bytes and `advance` requires in-bounds steps as machine-checked contracts. |
| `bit_reservoir.rs` (port of `fill_bit_buffer` + `get_bits!`, 64-bit variant) | **DEC-BITBUF-01**, **DEC-PANIC-02** (64-bit instance) | The normalization invariant `num_bits <= 61 && bit_buf >> num_bits == 0` is preserved by refill and extraction; under it, the defensive write-back mask `bit_buf &= (1 << num_bits) - 1` (`inflate/core.rs:2061`) is a no-op and its shift cannot overflow. **Found while proving:** `fill_bit_buffer` guarantees ≥ 30 buffered bits, not the "at least 32" its doc comment claims (`num_bits ∈ {30, 31}` skips the refill); 30 is still sufficient for the longest decode step. |
| `lz_match.rs` (port of `transfer` / `apply_match` from `inflate/core.rs`) | **DEC-MATCH-01** (home of past issue #161) | Under the property's preconditions: (a) *panic-freedom* — no out-of-bounds access, and the original's six live release `assert!`s are discharged statically at the same positions; (b) *frame* — only `out[out_pos..out_pos+match_len]` is modified, in both wrapping and non-wrapping modes; (c) *functional correctness* (non-wrapping mode, all three `transfer` branches and both `apply_match` fast paths) — every copied byte equals `old_out[out_pos - dist + (i % dist)]`, the RFC 1951 back-reference semantics with periodic extension (lean-zip's `resolveLZ77` / `direct_match_implies_modular`). |
| `adler32.rs` (verified replacement for the `adler2` dependency's role) | discharges **DEC-ADLER-01**'s out-of-scope assumption | Executable `update_adler32` proved equal to the RFC 1950 §8 mathematical definition; concatenation lemmas prove chunking-independence (absorbing `d1 + d2` equals absorbing `d1` then `d2`), the spec-level core of DEC-ADLER-01. Differentially tested against `adler2` itself. |
| `stored_block.rs` (byte-level model of `deflate/stored.rs` + `flush_block`'s raw-block arm / the `RawHeader` decode states) | **RT-01** (stored blocks), **ENC-STORED-01** (framing clause), **ENC-SIZE-01** (adopted linear-bound form), **DEC-PANIC-01** (stored slice) | `lemma_stored_roundtrip`: decoding the encoding is the identity for *every* byte sequence — the analog of lean-zip's level-0 rung `inflate_deflateStoredPure`. Per block `LEN` equals the payload length and `NLEN == !LEN`. Size bound `|out| <= |data| + 5·(|data|/0xFFFF) + 5`, witnessing the `a·len + b` bound [DRV-01] needs. Executable encoder and decoder proved equal to the specs; the decoder is total (malformed input → `None`, never a panic). |

## Differential testing (`tests_native/`)

The verified crate compiles to real machine code (`verus --compile`). The
test binary checks, over inputs crossing all the block-size edges (empty, 1,
0xFFFE, 0xFFFF, 0x10000, 0x1FFFF, 200 KB pseudo-random):

* verified `encode_stored` output is accepted byte-for-byte by the **real**
  `miniz_oxide::inflate::decompress_to_vec`;
* the **real** `miniz_oxide::deflate::compress_to_vec(data, 0)` output is
  accepted by the verified `decode_stored`;
* the verified adler32 agrees with the `adler2` crate, one-shot and chunked.

This ties the verified wire-format model to the actual implementation in both
directions.

## Running

```
./verify.sh          # verify all 93 conditions
./verify.sh --test   # also compile and run the differential tests
```

`verify.sh` expects a built Verus checkout at `~/research/verus` (override
with `VERUS_HOME`); build it with
`cd verus/source && source ../tools/activate && vargo build --release`.

## Trust base and deviations

* Verus itself (SMT-based; Z3 4.16.0) and its `vstd` specifications for
  `std` slice/Vec operations.
* Ports are line-faithful except where noted in each file's header:
  `fill`/`Cell`/`split_at_mut` idioms are replaced by
  semantics-equivalent verified forms, private fields become `pub` so
  invariants can be `open`, and two implicit assumptions of the original
  become explicit preconditions (`len + 258 <= usize::MAX` in `lz_match`;
  low FCHECK bits clear in `add_fcheck`).
* The stored-block codec models the byte-aligned wire format that
  `flush_block` emits for raw blocks, not the `CompressorOxide` state
  machine that produces it; the differential tests bridge that gap
  empirically.

## Not covered (future work)

The natural next rungs, in lean-zip's order: Huffman table construction
(Kraft ⟹ prefix-free ⟹ deterministic decode — `[ENC-HUFF-01]`,
`[DEC-HUFF-01]`), the full `decompress` state machine (`[DEC-PANIC-01]` in
full), fixed/dynamic-block round-trips, and the streaming wrappers'
accounting (`[DEC-ACCT-01]`, `[STREAM-ACCT-01]`). lean-zip's experience
(~4,250 lines for the core correctness chain, ~46k lines of proof total)
calibrates the cost.
