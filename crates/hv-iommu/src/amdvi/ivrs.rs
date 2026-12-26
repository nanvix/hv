// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv takes from the firmware's IVRS at boot (docs/architecture/boot.md, "AMD-Vi first"): the
//! IOMMUs and their registers, and the memory that the IVMD blocks list, which hv marks `Reserved`
//! before it allocates anything, as it does VT-d's RMRRs. Without a valid IVRS, hv refuses to
//! start on an AMD platform, since AMD-Vi is what keeps devices out of its memory. `take` decides
//! that, and makes the refusals that need only the table; the bring-up makes those that need the
//! IOMMUs' registers. `Refusal` says why.
//!
//! An IOMMU may appear in IVHD blocks of several types (§5.2). hv reads the blocks of one type,
//! as Linux does: the highest of those at the first block's DeviceID. It refuses an IVRS that
//! describes an IOMMU only in blocks of other types, which hv would leave undriven, and its devices'
//! DMA untranslated. One PCI function may hold several IOMMUs, each with a capability block of its
//! own (§3.1), so two blocks describe the same IOMMU only where their DeviceID, capability offset,
//! and register base are all the same (`spec::describes`). hv drives at most one IOMMU in a
//! function, and refuses two there in blocks of the type that it reads, too.
//!
//! Each IOMMU's register window, which the root's tables and the DMA domain leave out, is
//! `regs::window`'s: 512 KBytes where it has performance counters, and 16 KBytes otherwise (§2.3).
//! The block says which: PCSup in the EFR image of a type-11h or -40h block, or, in a type-10h
//! block, PNCounters or PNBanks nonzero (Table 94). Without IVinfo's EFRSup, those fields are
//! reserved, and hv reads no counters. The bring-up refuses an IOMMU whose EFR gives another
//! window.

use alloc::vec::Vec;
use core::fmt;

#[cfg(verus_only)]
use hv_acpi::bytes::spec::spec_u32;
#[cfg(verus_only)]
use hv_acpi::ivrs::spec::blocks;
use hv_acpi::ivrs::{Block, EFR_SUP, IVHD_10H, Ivhd, Ivrs as Table};
use hv_mm::table::iommu::{Reserved, Unit};
use vstd::prelude::*;

use super::{regs, sysmgt};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The most IOMMUs that hv drives: their 8-byte completion store words share a frame of 4 KiB.
pub const MAX_IOMMUS: usize = 512;

/// The size fields of an IOMMU's register window (`Unit`), 2^n pages of 4 KiB: `regs::window`'s 16
/// KBytes, or its 512 KBytes with performance counters.
pub const WINDOW_16K: u8 = 2;

pub const WINDOW_512K: u8 = 7;

/// A type-10h block's IOMMU Feature Reporting (Table 94): PNCounters (bits 16:13) and PNBanks
/// (bits 22:17), the performance counters per bank and their banks.
pub const PN_COUNTERS: u32 = 0xf << 13;

pub const PN_BANKS: u32 = 0x3f << 17;

/// A type-11h or -40h block's IOMMU Attributes: HATDis (bit 0), with which the IOMMU doesn't
/// translate through host tables (Tables 98 and 102). A type-10h block's bit 0 there is XTSup
/// (Table 94), so hv reads HATDis only in the other two, and only with IVinfo's EFRSup, without
/// which type 11h's fields are reserved, as it reads the counters.
pub const HAT_DIS: u32 = 1 << 0;

/// An IOMMU that an IVHD block describes: its own DeviceID on segment 0, where its capability block
/// lies in that function's configuration space, its registers' base, the block's flags, whether
/// the block says that the IOMMU has performance counters, and so a 512-KByte window, and whether
/// it sets HATDis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Iommu {
    pub device_id: u16,
    pub capability_offset: u16,
    pub base: u64,
    pub flags: u8,
    pub counters: bool,
    pub hat_dis: bool,
}

/// What hv takes from the IVRS. hv-mm decides which frames the IVMD ranges and the IOMMUs'
/// registers touch, and refuses the records that make no sense (`FrameTable::from_platform`).
pub struct Ivrs {
    /// `IVinfo` (Table 88): EFRSup, DMA remap support, and the address sizes, PAsize among them.
    pub info: u32,
    /// The IVHD type that hv reads.
    pub kind: u8,
    /// The IOMMUs, in table order.
    pub iommus: Vec<Iommu>,
    /// Each IOMMU's registers, in the order of `iommus`: their base and window (`spec::window`).
    pub windows: Vec<Unit>,
    /// The memory that IVMD blocks list, unity and exclusion ranges alike: each one's first and
    /// last byte.
    pub ivmds: Vec<Reserved>,
    /// Each DeviceID's SysMgt, from the device entries of the IVHDs that hv reads (`sysmgt::of`).
    pub sysmgt: Vec<u8>,
    /// The end of the entry identity map, which reaches the IOMMUs' registers.
    pub identity_end: u64,
}

/// Why hv refuses the IVRS. Each one is a check of the bare-metal report (docs/bare-metal.md).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The firmware lists no IVRS.
    NoIvrs,
    /// hv-acpi's parser rejects the IVRS.
    Table(hv_acpi::Error),
    /// The IVRS describes no IOMMU.
    NoIommu,
    /// An IVHD describes an IOMMU outside PCI segment 0.
    Segment { device_id: u16, segment: u16 },
    /// Only IVHDs of types that hv doesn't read describe the IOMMU whose capability block lies at
    /// `offset` in the function at `device_id`, and whose registers lie at `base`.
    Unread { device_id: u16, offset: u16, base: u64 },
    /// Two IVHDs of the type that hv reads give the same DeviceID: they describe one IOMMU twice, or
    /// two IOMMUs of one function (§3.1).
    Duplicate { device_id: u16 },
    /// An IOMMU's register base is 0, or not 512-KByte aligned (`regs::WINDOW_ALIGN`).
    Base { device_id: u16, base: u64 },
    /// Two IOMMUs share a register base.
    SharedBase { base: u64 },
    /// The IVRS lists more IOMMUs than hv drives.
    TooManyIommus,
    /// The registers of the IOMMU at `base` run past the entry identity map.
    BeyondIdentity { base: u64 },
    /// An IVMD's range runs past the end of the address space.
    Ivmd { start: u64 },
    /// The IVRS has a block of type `kind`, which hv doesn't know, so it could describe an IOMMU.
    Unknown { kind: u8 },
    /// An END_OF_RANGE device entry for this DeviceID follows no open start.
    RangeUnopened { last: u16 },
    /// A range of device entries ends below its first DeviceID.
    RangeBackwards { first: u16, last: u16 },
    /// A range's start at `next` comes while the one from `first` is open.
    RangeNested { first: u16, next: u16 },
    /// A range's start at this DeviceID is still open at the end of its IVHD.
    RangeUnclosed { first: u16 },
}

/// Takes the IOMMUs, the IVMD ranges, and each DeviceID's SysMgt from `table`, the firmware's IVRS,
/// if it lists one, and leaves out no IOMMU and no range (`spec::taken`). The IOMMUs must lie on
/// segment 0, with distinct, nonzero, 512-KByte-aligned register bases, at most `MAX_IOMMUS` of
/// them, whose registers lie below `identity_end`, on the entry identity map, where hv brings them
/// up.
pub fn take(table: Option<&[u8]>, identity_end: u64) -> (r: Result<Ivrs, Refusal>)
    ensures
        r matches Ok(ivrs) ==> {
            &&& table matches Some(bytes) && spec::taken(bytes@, ivrs)
            &&& 1 <= ivrs.iommus@.len() <= MAX_IOMMUS
            &&& spec::valid(ivrs.iommus@)
            &&& spec::reachable(ivrs.iommus@, ivrs.windows@, identity_end)
            &&& sysmgt::values(ivrs.sysmgt@)
            &&& ivrs.identity_end == identity_end
        },
{
    let bytes = match table {
        Some(bytes) => bytes,
        None => return Err(Refusal::NoIvrs),
    };
    let table = match Table::parse(bytes) {
        Ok(table) => table,
        Err(error) => return Err(Refusal::Table(error)),
    };
    // The first IVHD's DeviceID, and the highest type of the blocks that give it.
    let mut first: Option<u16> = None;
    let mut kind: u8 = 0;
    for block in it: table.blocks()
        invariant
            it.seq() == blocks(table.spec_table()),
            spec::read(it.seq().take(it.index())) == match first {
                Some(id) => Some((id, kind)),
                None => None,
            },
    {
        assert(it.seq().take(it.index() + 1).drop_last() =~= it.seq().take(it.index()));
        if let Block::Ivhd(ivhd) = block {
            match first {
                None => {
                    first = Some(ivhd.device_id);
                    kind = ivhd.kind;
                },
                Some(id) => {
                    if ivhd.device_id == id && ivhd.kind > kind {
                        kind = ivhd.kind;
                    }
                },
            }
        }
    }
    if first.is_none() {
        return Err(Refusal::NoIommu);
    }
    let efr_sup = table.info() & EFR_SUP != 0;
    let mut iommus: Vec<Iommu> = Vec::new();
    let mut windows: Vec<Unit> = Vec::new();
    let mut ivmds: Vec<Reserved> = Vec::new();
    let ghost info = spec_u32(table.spec_table()@, 36);
    for block in it: table.blocks()
        invariant
            it.seq() == blocks(table.spec_table()),
            efr_sup == (info & EFR_SUP != 0),
            spec::gives(it.seq().take(it.index()), kind, info, iommus@, ivmds@),
            forall|j: int| 0 <= j < it.index() ==> spec::usable(#[trigger] it.seq()[j]),
            spec::paired(iommus@, windows@),
    {
        proof {
            proofs::lemma_next(it.seq(), it.index(), kind, info, iommus@, ivmds@);
        }
        match block {
            Block::Ivhd(ivhd) => {
                if ivhd.segment != 0 {
                    return Err(
                        Refusal::Segment { device_id: ivhd.device_id, segment: ivhd.segment },
                    );
                }
                if ivhd.kind == kind {
                    let counters = efr_sup && has_counters(ivhd.efr, ivhd.features);
                    iommus.push(
                        Iommu {
                            device_id: ivhd.device_id,
                            capability_offset: ivhd.capability_offset,
                            base: ivhd.base_address,
                            flags: ivhd.flags,
                            counters,
                            hat_dis: efr_sup && ivhd.kind != IVHD_10H && ivhd.features & HAT_DIS
                                != 0,
                        },
                    );
                    let size = if counters {
                        WINDOW_512K
                    } else {
                        WINDOW_16K
                    };
                    windows.push(Unit { base: ivhd.base_address, size });
                }
            },
            Block::Ivmd(ivmd) => {
                if ivmd.length > 0 {
                    match ivmd.start_address.checked_add(ivmd.length - 1) {
                        Some(last) => ivmds.push(Reserved { base: ivmd.start_address, last }),
                        None => return Err(Refusal::Ivmd { start: ivmd.start_address }),
                    }
                }
            },
            Block::Other { kind } => return Err(Refusal::Unknown { kind }),
        }
    }
    // A block at the first IVHD's DeviceID has the type read, so there's at least one.
    if iommus.is_empty() {
        return Err(Refusal::NoIommu);
    }
    for block in it: table.blocks()
        invariant
            it.seq() == blocks(table.spec_table()),
            forall|j: int|
                0 <= j < it.index() ==> (#[trigger] it.seq()[j] matches Block::Ivhd(h)
                    ==> spec::described(h, iommus@)),
    {
        match block {
            Block::Ivhd(ivhd) if !described(iommus.as_slice(), &ivhd) => {
                return Err(
                    Refusal::Unread {
                        device_id: ivhd.device_id,
                        offset: ivhd.capability_offset,
                        base: ivhd.base_address,
                    },
                );
            },
            _ => {},
        }
    }
    if iommus.len() > MAX_IOMMUS {
        return Err(Refusal::TooManyIommus);
    }
    check(iommus.as_slice())?;
    let mut i: usize = 0;
    while i < windows.len()
        invariant
            i <= windows@.len(),
            spec::paired(iommus@, windows@),
            forall|k: int|
                0 <= k < i ==> #[trigger] spec::on_identity_map(windows@[k], identity_end),
        decreases windows.len() - i,
    {
        let window = windows[i];
        let on_map = match window.frames() {
            Some(frames) => frames.start + frames.pages <= identity_end / 0x1000,
            None => false,
        };
        if !on_map {
            return Err(Refusal::BeyondIdentity { base: window.base });
        }
        i += 1;
    }
    let sysmgt = sysmgt::of(&table, kind)?;
    proof {
        let all = blocks(table.spec_table());
        assert(all.take(all.len() as int) =~= all);
    }
    Ok(Ivrs { info: table.info(), kind, iommus, windows, ivmds, sysmgt, identity_end })
}

/// Whether an IVHD block with EFR image `efr` (types 11h and 40h) or IOMMU Feature Reporting
/// `features` (type 10h) says that its IOMMU has performance counters: PCSup in the image, or
/// PNCounters or PNBanks nonzero, since Table 94 has them absent only when both are 0.
fn has_counters(efr: Option<u64>, features: u32) -> (r: bool)
    ensures
        r == spec::has_counters(efr, features),
{
    match efr {
        Some(efr) => regs::features(efr, 0).pc_sup,
        None => features & (PN_COUNTERS | PN_BANKS) != 0,
    }
}

/// Whether one of `iommus` is the IOMMU that `ivhd` describes.
fn described(iommus: &[Iommu], ivhd: &Ivhd<'_>) -> (r: bool)
    ensures
        r == spec::described(*ivhd, iommus@),
{
    let mut i: usize = 0;
    while i < iommus.len()
        invariant
            i <= iommus@.len(),
            forall|k: int| 0 <= k < i ==> !spec::describes(*ivhd, #[trigger] iommus@[k]),
        decreases iommus.len() - i,
    {
        let iommu = iommus[i];
        if iommu.device_id == ivhd.device_id && iommu.capability_offset == ivhd.capability_offset
            && iommu.base == ivhd.base_address {
            return true;
        }
        i += 1;
    }
    false
}

/// Checks that each of `iommus` has a nonzero, 512-KByte-aligned register base, and that no two
/// share a DeviceID or a base (`spec::valid`).
fn check(iommus: &[Iommu]) -> (r: Result<(), Refusal>)
    ensures
        r is Ok <==> spec::valid(iommus@),
{
    let mut i: usize = 0;
    while i < iommus.len()
        invariant
            i <= iommus@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] spec::aligned(iommus@[k]),
            forall|j: int, k: int|
                #![trigger iommus@[j], iommus@[k]]
                0 <= j < k < i ==> spec::apart(iommus@[j], iommus@[k]),
        decreases iommus.len() - i,
    {
        let iommu = iommus[i];
        if iommu.base == 0 || iommu.base & (regs::WINDOW_ALIGN - 1) != 0 {
            proof {
                assert(!spec::aligned(iommus@[i as int]));
            }
            return Err(Refusal::Base { device_id: iommu.device_id, base: iommu.base });
        }
        let mut j: usize = 0;
        while j < i
            invariant
                j <= i < iommus@.len(),
                iommu == iommus@[i as int],
                forall|k: int| 0 <= k < j ==> #[trigger] spec::apart(iommus@[k], iommu),
            decreases i - j,
        {
            let other = iommus[j];
            if other.device_id == iommu.device_id || other.base == iommu.base {
                proof {
                    assert(!spec::apart(iommus@[j as int], iommus@[i as int]));
                }
                return Err(
                    if other.device_id == iommu.device_id {
                        Refusal::Duplicate { device_id: iommu.device_id }
                    } else {
                        Refusal::SharedBase { base: iommu.base }
                    },
                );
            }
            j += 1;
        }
        i += 1;
    }
    Ok(())
}

/// The line that hv logs when it refuses the IVRS, after "hv: error: ", for hv's log and for the
/// bare-metal tools that predict it. Verus has no model of `core::fmt`, so it skips this
/// (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("hv refuses to start: ")?;
        match self {
            Refusal::NoIvrs => f.write_str("the firmware lists no IVRS"),
            Refusal::Table(error) => write!(f, "the IVRS: {error:?}"),
            Refusal::NoIommu => f.write_str("the IVRS describes no IOMMU"),
            Refusal::Segment {
                device_id,
                segment,
            } => write!(
                f,
                "the IOMMU at DeviceID {device_id:#06x} lies on PCI segment {segment:#06x}, not 0"
            ),
            Refusal::Unread {
                device_id,
                offset,
                base,
            } => write!(
                f,
                "the IVRS describes the IOMMU at DeviceID {device_id:#06x}, with its capability \
                 block at {offset:#x} and its registers at {base:#x}, only in IVHD types that hv \
                 doesn't read"
            ),
            Refusal::Duplicate {
                device_id,
            } => write!(
                f,
                "the IVRS describes one IOMMU at DeviceID {device_id:#06x} twice, or two there"
            ),
            Refusal::Base {
                device_id,
                base,
            } => write!(
                f,
                "the IOMMU at DeviceID {device_id:#06x} has its registers at {base:#x}, which \
                 isn't a nonzero, 512-KByte-aligned base"
            ),
            Refusal::SharedBase { base } => {
                write!(f, "two IOMMUs share the register base {base:#x}")
            },
            Refusal::TooManyIommus => write!(f, "more than {MAX_IOMMUS} IOMMUs"),
            Refusal::BeyondIdentity { base } => {
                write!(f, "the IOMMU at {base:#x} lies beyond the entry identity map")
            },
            Refusal::Ivmd { start } => {
                write!(f, "the IVMD range at {start:#x} runs past the end of the address space")
            },
            Refusal::Unknown { kind } => {
                write!(f, "the IVRS has a block of type {kind:#04x}, which hv doesn't know")
            },
            Refusal::RangeUnopened {
                last,
            } => write!(
                f,
                "the IVRS's device entries end a range at DeviceID {last:#06x} that none started"
            ),
            Refusal::RangeBackwards {
                first,
                last,
            } => write!(
                f,
                "the IVRS's device entries end the range from DeviceID {first:#06x} below it, at \
                 {last:#06x}"
            ),
            Refusal::RangeNested {
                first,
                next,
            } => write!(
                f,
                "the IVRS's device entries start a range at DeviceID {next:#06x} inside the one \
                 from {first:#06x}"
            ),
            Refusal::RangeUnclosed {
                first,
            } => write!(
                f,
                "the IVRS's device entries leave the range from DeviceID {first:#06x} open"
            ),
        }
    }
}

} // verus!
