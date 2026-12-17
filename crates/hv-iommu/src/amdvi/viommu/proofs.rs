// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: the decoded bases are aligned to their regions' sizes.

use vstd::prelude::*;

use super::*;

verus! {

/// Each region's decoded base is aligned to the region's size: its base field's low bit is the
/// region's size's.
pub proof fn lemma_decode(vf_low: u32, vf_high: u32, cntl_low: u32, cntl_high: u32)
    ensures
        (((vf_high as u64) << 32u64) | ((vf_low & VF_BASE) as u64)) % 0x1000_0000 == 0,
        (((cntl_high as u64) << 32u64) | ((cntl_low & CNTL_BASE) as u64)) % 0x40_0000 == 0,
{
    assert((((vf_high as u64) << 32u64) | ((vf_low & 0xf000_0000u32) as u64)) % 0x1000_0000 == 0)
        by (bit_vector);
    assert((((cntl_high as u64) << 32u64) | ((cntl_low & 0xffc0_0000u32) as u64)) % 0x40_0000 == 0)
        by (bit_vector);
}

} // verus!
