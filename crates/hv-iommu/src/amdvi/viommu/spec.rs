// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the IOMMU's vendor-specific blocks say of the vIOMMU's regions, where they lie on the
//! capability list of the IOMMU's function (PCI Local Bus Specification 3.0, §6.7), and the frames
//! that hv keeps for them (§3.3, §3.5, §3.6).

use vstd::prelude::*;

use super::*;

verus! {

/// The offset that the pointer field in bits 7:0 of `p` gives, with its reserved bits 1:0 masked.
pub open spec fn pointer(p: u32) -> u16 {
    (p & POINTER) as u16
}

/// Capability header `h` heads one of the IOMMU's vendor-specific blocks: CapID 09h, CapType 01h.
pub open spec fn iommu_block(h: u32) -> bool {
    h & 0xff == VSC_ID && h >> 24u32 == VSC_TYPE
}

/// Where the capability list of the function whose configuration space `config` reads starts: at
/// the Capabilities Pointer, where Status has the list, and at 00h, its end, otherwise.
pub open spec fn first<C: Config>(config: &C) -> u16 {
    if config.word(COMMAND_STATUS) & CAP_LIST == 0 {
        0
    } else {
        pointer(config.word(CAP_POINTER))
    }
}

/// The offsets of the IOMMU's blocks on the list from the capability at `at`, in list order, through
/// each capability's pointer to the next, until one of 00h; `None` where hv refuses the list: it
/// points into the configuration header, holds more than `left` capabilities from `at`, or has a
/// block of the IOMMU's past `LAST_BLOCK`.
pub open spec fn walk<C: Config>(config: &C, at: u16, left: nat) -> Option<Seq<u16>>
    decreases left,
{
    if at == 0 {
        Some(Seq::empty())
    } else if at < FIRST_CAPABILITY || left == 0 {
        None
    } else {
        let header = config.word(at);
        let rest = walk(config, pointer(header >> 8u32), (left - 1) as nat);
        if !iommu_block(header) {
            rest
        } else if at > LAST_BLOCK {
            None
        } else {
            prepend(seq![at], rest)
        }
    }
}

/// The offsets of the IOMMU's blocks on the capability list of the function whose configuration
/// space `config` reads, in list order; `None` where hv refuses the list.
pub open spec fn listed<C: Config>(config: &C) -> Option<Seq<u16>> {
    walk(config, first(config), MAX_CAPABILITIES as nat)
}

/// `head`, then the offsets of `rest`, where hv doesn't refuse `rest`.
pub open spec fn prepend(head: Seq<u16>, rest: Option<Seq<u16>>) -> Option<Seq<u16>> {
    match rest {
        Some(r) => Some(head + r),
        None => None,
    }
}

/// The offsets of `blocks`, in order.
pub open spec fn offsets(blocks: Seq<Block>) -> Seq<u16> {
    blocks.map_values(|b: Block| b.offset)
}

/// The block at `at` of the configuration space that `config` reads, decoded from its base
/// registers.
pub open spec fn block_at<C: Config>(config: &C, at: u16) -> Block {
    decode(
        at,
        config.word((at + VF_LOW) as u16),
        config.word((at + VF_HIGH) as u16),
        config.word((at + CNTL_LOW) as u16),
        config.word((at + CNTL_HIGH) as u16),
    )
}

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

/// Firmware enabled a region of block `b` at base 0.
pub open spec fn at_zero(b: Block) -> bool {
    ||| b.vf_enabled && b.vf == 0
    ||| b.cntl_enabled && b.cntl == 0
}

/// Frame `f` lies in a region that block `b` enabled: the Virtual Function MMIO region's 2^16
/// frames, or the Virtual Function Control MMIO region's 2^10.
pub open spec fn in_region(b: Block, f: nat) -> bool {
    ||| b.vf_enabled && b.vf as nat / 0x1000 <= f < b.vf as nat / 0x1000 + 0x1_0000
    ||| b.cntl_enabled && b.cntl as nat / 0x1000 <= f < b.cntl as nat / 0x1000 + 0x400
}

/// Frame `f` lies in a region that one of `blocks` enabled.
pub open spec fn kept(blocks: Seq<Block>, f: nat) -> bool {
    exists|i: int| 0 <= i < blocks.len() && #[trigger] in_region(blocks[i], f)
}

/// The units that hold block `b`'s enabled regions: the Virtual Function MMIO region's two halves,
/// then the Virtual Function Control MMIO region.
pub open spec fn block_units(b: Block) -> Seq<Unit> {
    let vf = if b.vf_enabled {
        seq![
            Unit { base: b.vf, size: VF_UNIT },
            Unit { base: (b.vf + VF_UNIT_BYTES) as u64, size: VF_UNIT },
        ]
    } else {
        Seq::empty()
    };
    let cntl = if b.cntl_enabled {
        seq![Unit { base: b.cntl, size: CNTL_UNIT }]
    } else {
        Seq::empty()
    };
    vf + cntl
}

/// The units that hold the enabled regions of `blocks`, in order.
pub open spec fn units(blocks: Seq<Block>) -> Seq<Unit>
    decreases blocks.len(),
{
    if blocks.len() == 0 {
        Seq::empty()
    } else {
        units(blocks.drop_last()) + block_units(blocks.last())
    }
}

} // verus!
