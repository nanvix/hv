// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas that evaluate the masks the models use.

use vstd::prelude::*;

use super::*;

verus! {

/// The address fields of paging-structure entries: bits 51:12, 51:21, and 51:30.
pub proof fn lemma_address_masks()
    ensures
        mask(51, 12) == 0x000f_ffff_ffff_f000u64,
        mask(51, 21) == 0x000f_ffff_ffe0_0000u64,
        mask(51, 30) == 0x000f_ffff_c000_0000u64,
{
    assert(mask(51, 12) == (u64::MAX >> 12u64) & (u64::MAX << 12u64));
    assert(mask(51, 21) == (u64::MAX >> 12u64) & (u64::MAX << 21u64));
    assert(mask(51, 30) == (u64::MAX >> 12u64) & (u64::MAX << 30u64));
    assert((u64::MAX >> 12u64) & (u64::MAX << 12u64) == 0x000f_ffff_ffff_f000u64) by (bit_vector);
    assert((u64::MAX >> 12u64) & (u64::MAX << 21u64) == 0x000f_ffff_ffe0_0000u64) by (bit_vector);
    assert((u64::MAX >> 12u64) & (u64::MAX << 30u64) == 0x000f_ffff_c000_0000u64) by (bit_vector);
}

} // verus!
