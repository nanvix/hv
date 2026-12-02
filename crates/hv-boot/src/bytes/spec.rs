// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The little-endian values of byte sequences.

use vstd::prelude::*;

verus! {

/// The little-endian `u16` at `s[off..off + 2]`.
pub open spec fn le_u16(s: Seq<u8>, off: int) -> u16 {
    (s[off] as u16) | ((s[off + 1] as u16) << 8)
}

/// The little-endian `u32` at `s[off..off + 4]`.
pub open spec fn le_u32(s: Seq<u8>, off: int) -> u32 {
    (le_u16(s, off) as u32) | ((le_u16(s, off + 2) as u32) << 16)
}

/// The little-endian `u64` at `s[off..off + 8]`.
pub open spec fn le_u64(s: Seq<u8>, off: int) -> u64 {
    (le_u32(s, off) as u64) | ((le_u32(s, off + 4) as u64) << 32)
}

} // verus!
