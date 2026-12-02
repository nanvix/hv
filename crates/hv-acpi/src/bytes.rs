// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Little-endian field reads.
#[cfg(verus_keep_ghost)]
pub mod spec;

use vstd::prelude::*;

verus! {

pub(crate) fn read_u16(b: &[u8], off: usize) -> (r: u16)
    requires
        off + 2 <= b.len(),
    ensures
        r == spec::spec_u16(b@, off as int),
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

pub(crate) fn read_u32(b: &[u8], off: usize) -> (r: u32)
    requires
        off + 4 <= b.len(),
    ensures
        r == spec::spec_u32(b@, off as int),
{
    (read_u16(b, off) as u32) | ((read_u16(b, off + 2) as u32) << 16)
}

} // verus!
