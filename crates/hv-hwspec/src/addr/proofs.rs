// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about page sizes.

use vstd::prelude::*;

use super::*;

verus! {

/// The page sizes in bytes, and the offsets within pages of each size.
pub proof fn lemma_page_sizes(addr: u64)
    ensures
        PageSize::Size4K.bytes() == 0x1000,
        PageSize::Size2M.bytes() == 0x20_0000,
        PageSize::Size4M.bytes() == 0x40_0000,
        PageSize::Size1G.bytes() == 0x4000_0000,
        PageSize::Size4K.offset(addr) == addr % 0x1000,
        PageSize::Size2M.offset(addr) == addr % 0x20_0000,
        PageSize::Size4M.offset(addr) == addr % 0x40_0000,
        PageSize::Size1G.offset(addr) == addr % 0x4000_0000,
{
    assert(1u64 << 12u64 == 0x1000) by (bit_vector);
    assert(1u64 << 21u64 == 0x20_0000) by (bit_vector);
    assert(1u64 << 22u64 == 0x40_0000) by (bit_vector);
    assert(1u64 << 30u64 == 0x4000_0000) by (bit_vector);
    assert(mask(11, 0) == (u64::MAX >> 52u64) & (u64::MAX << 0u64));
    assert(mask(20, 0) == (u64::MAX >> 43u64) & (u64::MAX << 0u64));
    assert(mask(21, 0) == (u64::MAX >> 42u64) & (u64::MAX << 0u64));
    assert(mask(29, 0) == (u64::MAX >> 34u64) & (u64::MAX << 0u64));
    assert(addr & ((u64::MAX >> 52u64) & (u64::MAX << 0u64)) == addr % 0x1000) by (bit_vector);
    assert(addr & ((u64::MAX >> 43u64) & (u64::MAX << 0u64)) == addr % 0x20_0000) by (bit_vector);
    assert(addr & ((u64::MAX >> 42u64) & (u64::MAX << 0u64)) == addr % 0x40_0000) by (bit_vector);
    assert(addr & ((u64::MAX >> 34u64) & (u64::MAX << 0u64)) == addr % 0x4000_0000) by (bit_vector);
}

} // verus!
