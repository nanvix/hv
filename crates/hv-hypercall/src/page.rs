// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's copies of hypercall pages: the little-endian fields of an input page, and the
//! little-endian elements of an output page.

use vstd::prelude::*;

use hv_abi_verus::hypercall::PAGE_SIZE;
#[cfg(verus_only)]
use hv_spec::abi::decode::{le_u16, le_u32, le_u64};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A copy of a hypercall page, in hv's memory.
pub type Page = [u8; PAGE_SIZE];

/// The little-endian `u16` at `page[off..off + 2]`.
pub fn read_u16(page: &Page, off: usize) -> (v: u16)
    requires
        off + 2 <= PAGE_SIZE,
    ensures
        v == le_u16(page@, off as int),
{
    (page[off] as u16) | ((page[off + 1] as u16) << 8)
}

/// The little-endian `u32` at `page[off..off + 4]`.
pub fn read_u32(page: &Page, off: usize) -> (v: u32)
    requires
        off + 4 <= PAGE_SIZE,
    ensures
        v == le_u32(page@, off as int),
{
    (read_u16(page, off) as u32) | ((read_u16(page, off + 2) as u32) << 16)
}

/// The little-endian `u64` at `page[off..off + 8]`.
pub fn read_u64(page: &Page, off: usize) -> (v: u64)
    requires
        off + 8 <= PAGE_SIZE,
    ensures
        v == le_u64(page@, off as int),
{
    (read_u32(page, off) as u64) | ((read_u32(page, off + 4) as u64) << 32)
}

/// Writes `v`, little-endian, to `page[off..off + 8]`.
pub fn write_u64(page: &mut Page, off: usize, v: u64)
    requires
        off + 8 <= PAGE_SIZE,
    ensures
        final(page)@ == old(page)@.take(off as int) + spec::le_bytes(v) + old(page)@.skip(off + 8),
        le_u64(final(page)@, off as int) == v,
{
    let ghost before = page@;
    page[off] = v as u8;
    page[off + 1] = (v >> 8u64) as u8;
    page[off + 2] = (v >> 16u64) as u8;
    page[off + 3] = (v >> 24u64) as u8;
    page[off + 4] = (v >> 32u64) as u8;
    page[off + 5] = (v >> 40u64) as u8;
    page[off + 6] = (v >> 48u64) as u8;
    page[off + 7] = (v >> 56u64) as u8;
    proof {
        proofs::lemma_write_u64(before, page@, off as int, v);
    }
}

} // verus!
