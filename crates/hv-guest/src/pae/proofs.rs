// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the walk of PAE paging.

use hv_hwspec::bits::*;
use vstd::prelude::*;

verus! {

/// Bits 31:30 of a linear address select one of the four PDPTE registers.
pub(super) proof fn lemma_pdpte_index(la: u64)
    ensures
        bits(la, 31, 30) < 4,
{
    assert(mask(31, 30) == (u64::MAX >> 32u64) & (u64::MAX << 30u64));
    assert((la & ((u64::MAX >> 32u64) & (u64::MAX << 30u64))) >> 30u64 < 4) by (bit_vector);
}

} // verus!
