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

/// `new` is `old`, except perhaps for the `n` bytes from `off`.
pub open spec fn unchanged(old: Seq<u8>, new: Seq<u8>, off: int, n: int) -> bool {
    &&& new.len() == old.len()
    &&& forall|i: int| 0 <= i < old.len() && !(off <= i < off + n) ==> #[trigger] new[i] == old[i]
}

} // verus!
