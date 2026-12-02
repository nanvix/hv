// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the layout of paging structures.

use hv_hwspec::bits::*;
use vstd::prelude::*;

verus! {

/// Entry addresses are 8-byte aligned.
pub(super) proof fn lemma_entry_aligned(table: u64, index: u64)
    ensures
        ((table & mask(51, 12)) | (index << 3)) & 7 == 0,
{
    hv_hwspec::bits::proofs::lemma_address_masks();
    assert(((table & 0x000f_ffff_ffff_f000u64) | (index << 3)) & 7 == 0) by (bit_vector);
}

} // verus!
