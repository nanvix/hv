// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the IOMMU's vendor-specific blocks say of the vIOMMU's regions (§3.3).

use vstd::prelude::*;

use super::*;

verus! {

/// The block at `offset` whose base registers read `vf_low`, `vf_high`, `cntl_low`, and
/// `cntl_high`: each region's base is its high half and its low half's base field, and the region
/// is enabled where its low half's Enable is set.
pub open spec fn decode(
    offset: u16,
    vf_low: u32,
    vf_high: u32,
    cntl_low: u32,
    cntl_high: u32,
) -> Block {
    Block {
        offset,
        vf: ((vf_high as u64) << 32u64) | ((vf_low & VF_BASE) as u64),
        vf_enabled: vf_low & ENABLE != 0,
        cntl: ((cntl_high as u64) << 32u64) | ((cntl_low & CNTL_BASE) as u64),
        cntl_enabled: cntl_low & ENABLE != 0,
    }
}

/// Block `b` lies where the configuration ports reach its registers, and each region's base is
/// aligned to the region's size, as its base field aligns it: 256 MBytes, and 4 MBytes.
pub open spec fn decoded(b: Block) -> bool {
    &&& FIRST_CAPABILITY <= b.offset <= LAST_BLOCK
    &&& b.offset % 4 == 0
    &&& b.vf % 0x1000_0000 == 0
    &&& b.cntl % 0x40_0000 == 0
}

} // verus!
