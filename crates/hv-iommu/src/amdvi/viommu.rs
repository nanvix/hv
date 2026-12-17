// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The virtualized IOMMU's MMIO regions (docs/architecture/boot.md, "AMD-Vi first"). An IOMMU with
//! the vIOMMU decodes two regions that firmware places (§2.10.2): the Virtual Function MMIO region,
//! a 4-KByte page for each 16-bit GuestID, 256 MBytes (§3.6), and the Virtual Function Control MMIO
//! region, 64 bytes for each, 4 MBytes (§3.5). Their bases lie in a vendor-specific capability block
//! of the IOMMU's PCI function, each with an Enable bit, with which the IOMMU decodes the region
//! (§3.3). *Reading:* §3.3 says only what a set Enable does, and hv reads a clear one as leaving the
//! region undecoded. hv keeps every region that firmware enabled from the root, as it keeps the
//! register windows. hv's glue reads the function's configuration space (`Config`); this module
//! decides where it reads, and what hv makes of it:
//! - `find` walks the function's capability list, and decodes each of the IOMMU's blocks in it;
//! - `units` gives the MMIO that hv keeps for them: each region that firmware enabled, whole.

use alloc::vec::Vec;
use core::fmt;

use hv_mm::table::iommu::Unit;
use vstd::prelude::*;

#[cfg(verus_only)]
use hv_mm::table::build::spec::covered;
#[cfg(verus_only)]
use hv_mm::table::iommu::spec::unit_ranges;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Reads of a PCI function's configuration space: through the configuration ports on hardware, and
/// of the simulated IOMMU's in host tests. Every read through one `Config` sees one configuration
/// space, `word`: the same offset reads the same doubleword.
pub trait Config {
    /// The doubleword at `offset` of the configuration space that the reads see.
    spec fn word(&self, offset: u16) -> u32;

    /// The doubleword at `offset`, which the configuration ports reach.
    fn read(&self, offset: u16) -> (value: u32)
        requires
            offset % 4 == 0,
            offset < 0x100,
        ensures
            value == self.word(offset),
    ;
}

/// The doubleword at 04h of a function's configuration header, whose bits 31:16 are its Status
/// register, and Status's Capabilities List (bit 4), set where the function has a list of
/// capabilities (PCI Local Bus Specification 3.0, §6.2.3).
pub const COMMAND_STATUS: u16 = 0x04;

pub const CAP_LIST: u32 = 1 << 20;

/// The doubleword at 34h, whose bits 7:0 are the Capabilities Pointer, the offset of the list's
/// first capability. Each capability's header holds the next one's offset in its bits 15:8, and
/// 00h ends the list. A pointer's bits 1:0 are reserved, so hv masks them off (§6.7).
pub const CAP_POINTER: u16 = 0x34;

pub const POINTER: u32 = 0xfc;

/// Capabilities lie from 40h, past the configuration header, to FFh, so a list holds at most one
/// for each doubleword there, as Linux's walk bounds it: a longer one loops.
pub const FIRST_CAPABILITY: u16 = 0x40;

pub const MAX_CAPABILITIES: u32 = 48;

/// The header of one of the IOMMU's vendor-specific blocks (Vendor Specific Capability Offset
/// 00h): CapID 09h, a vendor-specific capability, in bits 7:0, and CapType 01h, the IOMMU's, in
/// bits 31:24.
pub const VSC_ID: u32 = 0x09;

pub const VSC_TYPE: u32 = 0x01;

/// The block's base registers, by their offsets from its header (Vendor Specific Capability
/// Offsets 08h to 14h): the low and the high half of the Virtual Function MMIO region's base, then
/// of the Virtual Function Control MMIO region's.
pub const VF_LOW: u16 = 0x08;

pub const VF_HIGH: u16 = 0x0c;

pub const CNTL_LOW: u16 = 0x10;

pub const CNTL_HIGH: u16 = 0x14;

/// The last offset of a block whose base registers lie below 100h, where the ports reach them.
pub const LAST_BLOCK: u16 = 0xe8;

/// The low halves' fields: Enable, bit 0 of each, VF_Enable and VFCntl_Enable, RW1S, with which
/// the IOMMU decodes the region at its base and locks the base; VF_BaseAddress[31:28], which
/// aligns the Virtual Function MMIO region to its 256 MBytes; and VFCntl_BaseAddress[31:22], which
/// aligns the Virtual Function Control MMIO region to its 4 MBytes. Their other bits are reserved.
/// *Reading:* the base fields' descriptions name the Enable bits "Capability 110h [VF_Enable]" and
/// "Capability 118h [VFCntl_Enable]", which aren't the block's offsets: hv takes them to be the
/// Enable bits that the same registers define.
pub const ENABLE: u32 = 1;

pub const VF_BASE: u32 = 0xf000_0000;

pub const CNTL_BASE: u32 = 0xffc0_0000;

/// The units that hold the regions, whose size fields give 2^n pages of 4 KiB (hv-mm's `Unit`):
/// the Virtual Function MMIO region's 256 MBytes in two units of 2^15 pages, the most that the
/// field gives, and the Virtual Function Control MMIO region's 4 MBytes in one of 2^10.
pub const VF_UNIT: u8 = 15;

pub const VF_UNIT_BYTES: u64 = 0x800_0000;

pub const CNTL_UNIT: u8 = 10;

/// What one of the IOMMU's vendor-specific blocks says of the vIOMMU's regions: its offset in the
/// function's configuration space, and each region's base, and whether firmware enabled the region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block {
    pub offset: u16,
    pub vf: u64,
    pub vf_enabled: bool,
    pub cntl: u64,
    pub cntl_enabled: bool,
}

/// Why hv refuses an IOMMU's vIOMMU regions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The capability list of the IOMMU's function points into the configuration header, below
    /// 40h, or holds more than `MAX_CAPABILITIES` capabilities: hv can't read it one way.
    List { device_id: u16 },
    /// One of the IOMMU's vendor-specific blocks lies at `offset`, past `LAST_BLOCK`, where the
    /// configuration ports don't reach its base registers.
    Block { device_id: u16, offset: u16 },
    /// Firmware enabled a region at base 0, over the first frames of memory: the Virtual Function
    /// Control MMIO region if `control`, and the Virtual Function MMIO region otherwise.
    Base { device_id: u16, control: bool },
}

/// The IOMMU's vendor-specific blocks in the capability list of its function at `device_id`, whose
/// configuration space `config` reads, in list order: from the Capabilities Pointer, where Status
/// has the list, through each capability's pointer to the next, until one of 00h. A block is the
/// IOMMU's where its header holds CapID 09h and CapType 01h, whatever its length and its ID and
/// revision (Vendor Specific Capability Offset 04h) say, and hv decodes its base registers
/// (`decode`). Refuses a list that points into the configuration header or holds more than
/// `MAX_CAPABILITIES` capabilities, and a block of the IOMMU's past `LAST_BLOCK`. It reads only
/// doublewords below 100h, which the configuration ports reach. Its contract is complete: it gives
/// exactly the blocks that `spec::walk` finds in the configuration space that `config` sees, each
/// as `spec::block_at` decodes it there, and refuses exactly where `spec::walk` does.
pub fn find<C: Config>(config: &C, device_id: u16) -> (r: Result<Vec<Block>, Refusal>)
    ensures
        r matches Ok(blocks) ==> {
            &&& spec::listed(config) == Some(spec::offsets(blocks@))
            &&& forall|i: int|
                0 <= i < blocks@.len() ==> #[trigger] blocks@[i] == spec::block_at(
                    config,
                    blocks@[i].offset,
                )
            &&& forall|i: int| 0 <= i < blocks@.len() ==> #[trigger] spec::decoded(blocks@[i])
        },
        r is Err ==> spec::listed(config) is None,
{
    let mut blocks: Vec<Block> = Vec::new();
    if config.read(COMMAND_STATUS) & CAP_LIST == 0 {
        proof {
            assert(spec::offsets(blocks@) =~= Seq::<u16>::empty());
        }
        return Ok(blocks);
    }
    let mut at = pointer(config.read(CAP_POINTER));
    let mut seen: u32 = 0;
    proof {
        assert(spec::offsets(blocks@) =~= Seq::<u16>::empty());
        proofs::lemma_prepend_empty(spec::walk(config, at, MAX_CAPABILITIES as nat));
    }
    while at != 0
        invariant
            at % 4 == 0,
            at < 0x100,
            seen <= MAX_CAPABILITIES,
            spec::listed(config) == spec::prepend(
                spec::offsets(blocks@),
                spec::walk(config, at, (MAX_CAPABILITIES - seen) as nat),
            ),
            forall|i: int|
                0 <= i < blocks@.len() ==> #[trigger] blocks@[i] == spec::block_at(
                    config,
                    blocks@[i].offset,
                ),
            forall|i: int| 0 <= i < blocks@.len() ==> #[trigger] spec::decoded(blocks@[i]),
        decreases MAX_CAPABILITIES - seen,
    {
        if at < FIRST_CAPABILITY || seen == MAX_CAPABILITIES {
            return Err(Refusal::List { device_id });
        }
        let header = config.read(at);
        let ghost pre = blocks@;
        let next = pointer(header >> 8u32);
        if header & 0xff == VSC_ID && header >> 24u32 == VSC_TYPE {
            if at > LAST_BLOCK {
                return Err(Refusal::Block { device_id, offset: at });
            }
            let block = decode(
                at,
                config.read(at + VF_LOW),
                config.read(at + VF_HIGH),
                config.read(at + CNTL_LOW),
                config.read(at + CNTL_HIGH),
            );
            blocks.push(block);
            proof {
                assert(spec::offsets(blocks@) =~= spec::offsets(pre) + seq![at]);
                proofs::lemma_prepend_push(
                    spec::offsets(pre),
                    at,
                    spec::walk(config, next, (MAX_CAPABILITIES - seen - 1) as nat),
                );
            }
        }
        at = next;
        seen += 1;
    }
    proof {
        proofs::lemma_prepend_end(spec::offsets(blocks@));
    }
    Ok(blocks)
}

/// The offset that the pointer field in bits 7:0 of `p` gives, with its reserved bits 1:0 masked.
fn pointer(p: u32) -> (at: u16)
    ensures
        at == spec::pointer(p),
        at % 4 == 0,
        at < 0x100,
{
    proof {
        assert((p & 0xfc) % 4 == 0 && (p & 0xfc) < 0x100) by (bit_vector);
    }
    (p & POINTER) as u16
}

/// The block at `offset` whose base registers read `vf_low`, `vf_high`, `cntl_low`, and
/// `cntl_high`: each region's base is its high half and its low half's base field, and the region
/// is enabled where its low half's Enable is set. hv ignores the reserved bits (§3).
fn decode(offset: u16, vf_low: u32, vf_high: u32, cntl_low: u32, cntl_high: u32) -> (b: Block)
    requires
        FIRST_CAPABILITY <= offset <= LAST_BLOCK,
        offset % 4 == 0,
    ensures
        b == spec::decode(offset, vf_low, vf_high, cntl_low, cntl_high),
        spec::decoded(b),
{
    proof {
        proofs::lemma_decode(vf_low, vf_high, cntl_low, cntl_high);
    }
    Block {
        offset,
        vf: ((vf_high as u64) << 32u64) | ((vf_low & VF_BASE) as u64),
        vf_enabled: vf_low & ENABLE != 0,
        cntl: ((cntl_high as u64) << 32u64) | ((cntl_low & CNTL_BASE) as u64),
        cntl_enabled: cntl_low & ENABLE != 0,
    }
}

/// The MMIO that hv keeps from the root for the regions that `blocks`, those of the IOMMU at
/// `device_id`, describe, as the frame table takes it (hv-mm's `Unit`): each region that firmware
/// enabled, whole, and no other frame. hv reads a region that firmware left disabled as not
/// decoding (§3.3 says only what a set Enable does), and only a configuration write enables it,
/// which hv never makes, and the root can't, since hv hides the function from it: hv keeps nothing
/// for it. Refuses an enabled region at base 0, which would decode over the first frames of memory.
pub fn units(device_id: u16, blocks: &[Block]) -> (r: Result<Vec<Unit>, Refusal>)
    requires
        forall|i: int| 0 <= i < blocks@.len() ==> #[trigger] spec::decoded(blocks@[i]),
    ensures
        r matches Ok(units) ==> {
            &&& units@ == spec::units(blocks@)
            &&& forall|k: int| 0 <= k < units@.len() ==> (#[trigger] units@[k]).valid()
            &&& forall|f: nat| #[trigger]
                covered(unit_ranges(units@), f) <==> spec::kept(blocks@, f)
        },
        r is Err ==> exists|i: int| 0 <= i < blocks@.len() && #[trigger] spec::at_zero(blocks@[i]),
{
    let mut units: Vec<Unit> = Vec::new();
    let mut i: usize = 0;
    while i < blocks.len()
        invariant
            i <= blocks@.len(),
            forall|j: int| 0 <= j < blocks@.len() ==> #[trigger] spec::decoded(blocks@[j]),
            units@ == spec::units(blocks@.take(i as int)),
        decreases blocks.len() - i,
    {
        let b = blocks[i];
        let vf_zero = b.vf_enabled && b.vf == 0;
        let cntl_zero = b.cntl_enabled && b.cntl == 0;
        if vf_zero || cntl_zero {
            proof {
                assert(spec::at_zero(blocks@[i as int]));
            }
            return Err(Refusal::Base { device_id, control: !vf_zero });
        }
        let ghost pre = units@;
        proof {
            proofs::lemma_fits(b);
        }
        if b.vf_enabled {
            units.push(Unit { base: b.vf, size: VF_UNIT });
            units.push(Unit { base: b.vf + VF_UNIT_BYTES, size: VF_UNIT });
        }
        if b.cntl_enabled {
            units.push(Unit { base: b.cntl, size: CNTL_UNIT });
        }
        proof {
            assert(units@ =~= pre + spec::block_units(b));
            assert(blocks@.take(i + 1).drop_last() =~= blocks@.take(i as int));
            assert(blocks@.take(i + 1).last() == b);
        }
        i += 1;
    }
    proof {
        assert(blocks@.take(blocks@.len() as int) =~= blocks@);
        proofs::lemma_units(blocks@);
    }
    Ok(units)
}

/// The line that hv logs when it refuses an IOMMU's vIOMMU regions, after "hv refuses to start: ".
/// Verus has no model of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refusal::List {
                device_id,
            } => write!(
                f,
                "the capability list of the IOMMU at DeviceID {device_id:#06x} points into the \
                 configuration header or doesn't end within {MAX_CAPABILITIES} capabilities"
            ),
            Refusal::Block {
                device_id,
                offset,
            } => write!(
                f,
                "the IOMMU at DeviceID {device_id:#06x} has a vIOMMU block at {offset:#x}, where \
                 the configuration ports don't reach its base registers"
            ),
            Refusal::Base {
                device_id,
                control,
            } => write!(
                f,
                "firmware enabled the vIOMMU's Virtual Function {}MMIO region of the IOMMU at \
                 DeviceID {device_id:#06x} at base 0",
                if *control { "Control " } else { "" }
            ),
        }
    }
}

} // verus!
