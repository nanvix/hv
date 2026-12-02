// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Spec functions for little-endian fields.
use vstd::prelude::*;

verus! {

/// The little-endian `u16` at `b[off..off + 2]`.
pub open spec fn spec_u16(b: Seq<u8>, off: int) -> u16 {
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

/// The little-endian `u32` at `b[off..off + 4]`.
pub open spec fn spec_u32(b: Seq<u8>, off: int) -> u32 {
    (spec_u16(b, off) as u32) | ((spec_u16(b, off + 2) as u32) << 16)
}

} // verus!
