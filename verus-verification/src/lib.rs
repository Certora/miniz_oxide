//! Formal verification of miniz_oxide components using Verus.
//!
//! Each module is a faithful port of the corresponding miniz_oxide source,
//! annotated with specifications drawn from `fvr-properties.md` and the
//! lean-zip verification effort, and proved with Verus.

pub mod adler32;
pub mod bit_reservoir;
pub mod lz_match;
pub mod output_buffer;
pub mod stored_block;
pub mod zlib_header;
