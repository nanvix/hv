// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the paging structures of 32-bit paging.

use hv_hwspec::bits::*;
use vstd::prelude::*;

verus! {

/// Entry addresses are 4-byte aligned: bits 31:12 of CR3 or of a PDE, plus an index times 4.
pub(super) proof fn lemma_entry_aligned(base: u64, index: u64)
    ensures
        ((base & mask(31, 12)) | (index << 2)) & 3 == 0,
{
    assert(mask(31, 12) == (u64::MAX >> 32u64) & (u64::MAX << 12u64));
    assert(((base & ((u64::MAX >> 32u64) & (u64::MAX << 12u64))) | (index << 2)) & 3 == 0)
        by (bit_vector);
}

} // verus!
