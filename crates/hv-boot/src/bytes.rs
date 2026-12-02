// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Little-endian reads of the fields of byte-level records, such as the firmware's memory map.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(verus_only)]
use spec::{le_u16, le_u32, le_u64};

verus! {

/// The little-endian `u16` at `b[off..off + 2]`.
pub fn read_u16(b: &[u8], off: usize) -> (r: u16)
    requires
        off + 2 <= b.len(),
    ensures
        r == le_u16(b@, off as int),
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

/// The little-endian `u32` at `b[off..off + 4]`.
pub fn read_u32(b: &[u8], off: usize) -> (r: u32)
    requires
        off + 4 <= b.len(),
    ensures
        r == le_u32(b@, off as int),
{
    (read_u16(b, off) as u32) | ((read_u16(b, off + 2) as u32) << 16)
}

/// The little-endian `u64` at `b[off..off + 8]`.
pub fn read_u64(b: &[u8], off: usize) -> (r: u64)
    requires
        off + 8 <= b.len(),
    ensures
        r == le_u64(b@, off as int),
{
    (read_u32(b, off) as u64) | ((read_u32(b, off + 4) as u64) << 32)
}

} // verus!
