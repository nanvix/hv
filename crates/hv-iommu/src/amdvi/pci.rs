// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The IOMMUs' PCI functions (docs/architecture/boot.md, "The IOMMUs' PCI functions"). Each IOMMU
//! is also a function at its IVHD's DeviceID on segment 0, whose capability block, at the IVHD's
//! capability offset, says whether the IOMMU has Extended Feature Registers (EFRSup, Capability
//! Offset 00h) and where its register window decodes (Capability Offsets 04h and 08h). hv's glue
//! reads the block through the configuration ports and through the function's ECAM page, and
//! writes it; this module decides what to make of what the glue reads:
//! - Before the frame table, `check_offset` refuses a capability offset where the ports can't read
//!   the block, `check` refuses a function without the IOMMU's capability block, or whose block
//!   firmware locked (Enable) with another base than the IVHD's, and `ecam_page` finds the
//!   function's ECAM page from the MCFG.
//! - Once the frame table has accepted the window, `enabling` gives the two writes that set the
//!   IVHD's base with Enable, high half first (§3.2), where firmware left Enable clear, and
//!   `check_enabled` refuses a block that doesn't read them back. On an unlocked platform (hv.toml's
//!   `unsafe_unlocked_platform`), it lets Enable alone read back clear, as on QEMU's AMD IOMMU.
//! - Once each block holds its IVHD's base, which tells one IOMMU from another, `same` refuses an
//!   ECAM page that doesn't show the function that the ports reach: at 2a for a block that
//!   firmware locked, and after the writes for the others.

use core::fmt;

use hv_acpi::mcfg::McfgAllocation;
use vstd::prelude::*;

#[cfg(test)]
mod tests;

verus! {

/// The capability header's CapID (bits 7:0) and CapType (bits 18:16), which name the IOMMU's
/// block, and the bits that hold them; and its EFRSup (bit 27) (Capability Offset 00h).
pub const CAP_ID: u32 = 0x0f;

pub const CAP_TYPE: u32 = 0x3 << 16;

pub const CAP_MASK: u32 = 0x7_00ff;

pub const EFR_SUP: u32 = 1 << 27;

/// The header's defined fields, bits 28:0: CapID, CapPtr, CapType, CapRev, IotlbSup, HtTunnel,
/// NpCache, EFRSup, and CapExt; bits 31:29 are reserved.
pub const HEADER: u32 = 0x1fff_ffff;

/// Base Address Low's Enable (bit 0), which makes the window decode and locks the block's RW
/// registers until reset, and its address bits, 31:14 (Capability Offset 04h).
pub const ENABLE: u32 = 1 << 0;

pub const BASE_LOW: u32 = 0xffff_c000;

/// The capability block's first registers, as hv read them: the header, and the base's low and
/// high halves (Capability Offsets 00h, 04h, and 08h).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block {
    pub header: u32,
    pub base_low: u32,
    pub base_high: u32,
}

/// What hv learned of an IOMMU's block: whether the IOMMU has Extended Feature Registers, and
/// whether firmware locked the block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Found {
    pub efr_sup: bool,
    pub locked: bool,
}

/// Why hv refuses an IOMMU's PCI function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The IVHD's capability offset isn't a doubleword from `FIRST_OFFSET` to `LAST_OFFSET`.
    Offset { device_id: u16, offset: u16 },
    /// The IVHD's capability offset doesn't hold the IOMMU's capability block.
    Capability { device_id: u16, header: u32 },
    /// Firmware locked the block with another base than the IVHD's.
    Locked { device_id: u16, base: u64 },
    /// No segment-0 entry of the MCFG covers the function's bus.
    Bus { device_id: u16 },
    /// The function's ECAM page isn't 4-KByte-aligned, or lies past the entry identity map, where
    /// hv reads it.
    Page { device_id: u16, page: u64 },
    /// The ECAM page doesn't show the function that the ports reach, or the block doesn't hold the
    /// IVHD's base yet, which tells the IOMMU from another.
    Ecam { device_id: u16 },
    /// After hv wrote the IVHD's base with Enable, the block read back otherwise.
    Enable { device_id: u16, base_low: u32, base_high: u32 },
}

/// The capability offsets that hv reads a block at: past the configuration header, where the
/// capability list starts, up to the last offset whose block's three registers, at Capability
/// Offsets 00h, 04h, and 08h, lie below 100h, where the configuration ports reach.
pub const FIRST_OFFSET: u16 = 0x40;

pub const LAST_OFFSET: u16 = 0xf4;

/// Checks the capability offset `offset` that the IVHD of the IOMMU at `device_id` gives, before
/// hv reads the block there through the ports: a doubleword, as every capability is, from
/// `FIRST_OFFSET` to `LAST_OFFSET`.
pub fn check_offset(device_id: u16, offset: u16) -> (r: Result<(), Refusal>)
    ensures
        r is Ok <==> FIRST_OFFSET <= offset <= LAST_OFFSET && offset % 4 == 0,
{
    let reached = offset <= LAST_OFFSET && offset.is_multiple_of(4);
    if offset < FIRST_OFFSET || !reached {
        return Err(Refusal::Offset { device_id, offset });
    }
    Ok(())
}

/// The base that a block's registers hold.
pub open spec fn spec_base(block: Block) -> u64 {
    ((block.base_high as u64) << 32u64) | ((block.base_low & BASE_LOW) as u64)
}

/// The base that `block`'s registers hold.
pub fn base(block: &Block) -> (b: u64)
    ensures
        b == spec_base(*block),
{
    ((block.base_high as u64) << 32u64) | ((block.base_low & BASE_LOW) as u64)
}

/// Checks, before hv writes anything, the block that the ports read at the capability offset of
/// the IOMMU at `device_id`, whose IVHD gives the base `ivhd_base`: it must be the IOMMU's
/// capability block, and, if firmware locked it, hold `ivhd_base`.
pub fn check(device_id: u16, block: Block, ivhd_base: u64) -> (r: Result<Found, Refusal>)
    ensures
        r matches Ok(found) ==> {
            &&& block.header & CAP_MASK == CAP_TYPE | CAP_ID
            &&& found.efr_sup == (block.header & EFR_SUP != 0)
            &&& found.locked == (block.base_low & ENABLE != 0)
            &&& found.locked ==> spec_base(block) == ivhd_base
        },
{
    if block.header & CAP_MASK != CAP_TYPE | CAP_ID {
        return Err(Refusal::Capability { device_id, header: block.header });
    }
    let locked = block.base_low & ENABLE != 0;
    let held = base(&block);
    if locked && held != ivhd_base {
        return Err(Refusal::Locked { device_id, base: held });
    }
    Ok(Found { efr_sup: block.header & EFR_SUP != 0, locked })
}

/// The ECAM page of DeviceID `device_id` on segment 0, from the MCFG's `allocations`: in the first
/// segment-0 allocation whose buses hold the function's, at its base, which is bus 0's (PCI
/// Firmware Specification 3.3 §4.1.2), plus the DeviceID's 4 KiB. It must lie below
/// `identity_end`, where the entry identity map ends, since hv reads it there.
pub fn ecam_page(allocations: &[McfgAllocation], device_id: u16, identity_end: u64) -> (r: Result<
    u64,
    Refusal,
>)
    ensures
        r matches Ok(page) ==> page & 0xfff == 0 && page + 0x1000 <= identity_end,
{
    let bus = (device_id >> 8u16) as u8;
    let mut i: usize = 0;
    while i < allocations.len()
        invariant
            i <= allocations.len(),
        decreases allocations.len() - i,
    {
        let a = allocations[i];
        if a.segment == 0 && a.start_bus <= bus && bus <= a.end_bus {
            let offset = (device_id as u64) << 12u64;
            if a.base_address > u64::MAX - offset {
                return Err(Refusal::Page { device_id, page: a.base_address });
            }
            let page = a.base_address + offset;
            if page & 0xfff != 0 || page > identity_end || identity_end - page < 0x1000 {
                return Err(Refusal::Page { device_id, page });
            }
            return Ok(page);
        }
        i += 1;
    }
    Err(Refusal::Bus { device_id })
}

/// Checks that the function that the ECAM page shows is the one that the ports reach: the same
/// vendor and device ID, `ecam_id` and `ports_id` (Offset 00h), and the same capability block,
/// whose base tells one IOMMU from another of the same kind once it's the IVHD's, `ivhd_base`,
/// which `take` keeps distinct. So hv compares them after the block holds it: at 2a for a block
/// that firmware locked, and after `enabling`'s writes for the others. Before then, two IOMMUs of
/// the same kind may read alike, both with a base of 0, say, and a wrong MCFG entry could show the
/// other one. A block without the IVHD's base is refused too. Enable needn't be set: it's set
/// wherever the block locks, and on an unlocked platform it may read back clear (`check_enabled`).
/// hv compares the blocks' defined fields alone (`HEADER`, and `BASE_LOW` with `ENABLE`), since
/// the reserved ones may read anything.
pub fn same(
    device_id: u16,
    ivhd_base: u64,
    ports_id: u32,
    ports: Block,
    ecam_id: u32,
    ecam: Block,
) -> (r: Result<(), Refusal>)
    ensures
        r is Ok <==> {
            &&& ports_id == ecam_id
            &&& ports.header & HEADER == ecam.header & HEADER
            &&& ports.base_low & (BASE_LOW | ENABLE) == ecam.base_low & (BASE_LOW | ENABLE)
            &&& ports.base_high == ecam.base_high
            &&& spec_base(ports) == ivhd_base
        },
{
    let fields = BASE_LOW | ENABLE;
    let alike = ports_id == ecam_id && ports.header & HEADER == ecam.header & HEADER
        && ports.base_low & fields == ecam.base_low & fields && ports.base_high == ecam.base_high;
    if !alike || base(&ports) != ivhd_base {
        return Err(Refusal::Ecam { device_id });
    }
    Ok(())
}

/// The two writes that set the base `ivhd_base`, 512-KByte-aligned, with Enable: Base Address
/// High, then Base Address Low with Enable, which locks the block (§3.2).
pub fn enabling(ivhd_base: u64) -> (w: (u32, u32))
    ensures
        w.0 == (ivhd_base >> 32u64) as u32,
        w.1 == ((ivhd_base as u32) & BASE_LOW) | ENABLE,
{
    ((ivhd_base >> 32u64) as u32, ((ivhd_base as u32) & BASE_LOW) | ENABLE)
}

/// Checks the block that hv read back after `enabling`'s writes: the base `ivhd_base`, with Enable,
/// which locks the block, or, where the platform may be `unlocked` (hv.toml's
/// `unsafe_unlocked_platform`), without it. QEMU's AMD IOMMU needs that: its capability registers
/// are read-only and hold the IVHD's base with Enable clear, and its window decodes there anyway.
/// On hardware, a window that doesn't decode fails `start::check`. Returns whether Enable stuck.
pub fn check_enabled(device_id: u16, block: Block, ivhd_base: u64, unlocked: bool) -> (r: Result<
    bool,
    Refusal,
>)
    ensures
        r matches Ok(locked) ==> {
            &&& spec_base(block) == ivhd_base
            &&& locked == (block.base_low & ENABLE != 0)
            &&& locked || unlocked
        },
        r is Err ==> spec_base(block) != ivhd_base || (block.base_low & ENABLE == 0 && !unlocked),
{
    let locked = block.base_low & ENABLE != 0;
    if base(&block) != ivhd_base || !(locked || unlocked) {
        return Err(
            Refusal::Enable { device_id, base_low: block.base_low, base_high: block.base_high },
        );
    }
    Ok(locked)
}

/// The line that hv logs when it refuses an IOMMU's function, after "hv refuses to start: ". Verus
/// has no model of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refusal::Offset {
                device_id,
                offset,
            } => write!(
                f,
                "the IOMMU at DeviceID {device_id:#06x} has its capability block at {offset:#x}, \
                 not a doubleword from 40h to F4h"
            ),
            Refusal::Capability {
                device_id,
                header,
            } => write!(
                f,
                "the IOMMU at DeviceID {device_id:#06x} has no IOMMU capability block at its \
                 IVHD's offset (header {header:#010x})"
            ),
            Refusal::Locked {
                device_id,
                base,
            } => write!(
                f,
                "firmware locked the IOMMU at DeviceID {device_id:#06x} with its registers at \
                 {base:#x}, not at its IVHD's base"
            ),
            Refusal::Bus { device_id } => {
                write!(f, "no MCFG entry covers the bus of the IOMMU at DeviceID {device_id:#06x}")
            },
            Refusal::Page {
                device_id,
                page,
            } => write!(
                f,
                "the ECAM page of the IOMMU at DeviceID {device_id:#06x}, at {page:#x}, isn't \
                 aligned or lies past the entry identity map"
            ),
            Refusal::Ecam {
                device_id,
            } => write!(
                f,
                "the ECAM page of the IOMMU at DeviceID {device_id:#06x} doesn't show the function \
                 that the configuration ports reach"
            ),
            Refusal::Enable {
                device_id,
                base_low,
                base_high,
            } => write!(
                f,
                "the IOMMU at DeviceID {device_id:#06x} reads back \
                 {base_high:#010x}:{base_low:#010x} after hv wrote its base with Enable"
            ),
        }
    }
}

} // verus!
