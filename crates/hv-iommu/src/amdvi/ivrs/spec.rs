// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv takes from the IVRS, and what it requires of the IOMMUs and of their registers.

use hv_acpi::bytes::spec::spec_u32;
use hv_acpi::ivrs::spec::{blocks, valid_ivrs};
use hv_acpi::sdt::spec::table_at;

use super::*;

verus! {

/// IVHD `h` describes IOMMU `iommu`: it gives the same DeviceID and capability offset, since one
/// function may hold several IOMMUs (§3.1), and the same register base.
pub open spec fn describes(h: Ivhd, iommu: Iommu) -> bool {
    &&& h.device_id == iommu.device_id
    &&& h.capability_offset == iommu.capability_offset
    &&& h.base_address == iommu.base
}

/// One of `iommus` is the IOMMU that IVHD `h` describes.
pub open spec fn described(h: Ivhd, iommus: Seq<Iommu>) -> bool {
    exists|i: int| 0 <= i < iommus.len() && describes(h, #[trigger] iommus[i])
}

/// The first IVHD's DeviceID among `blocks`, and the type of the IVHDs that hv reads: the highest
/// at that DeviceID. `None` without an IVHD.
pub open spec fn read(blocks: Seq<Block>) -> Option<(u16, u8)>
    decreases blocks.len(),
{
    if blocks.len() == 0 {
        None
    } else {
        let before = read(blocks.drop_last());
        match blocks.last() {
            Block::Ivhd(h) => match before {
                Some((id, kind)) => if h.device_id == id && h.kind > kind {
                    Some((id, h.kind))
                } else {
                    before
                },
                None => Some((h.device_id, h.kind)),
            },
            _ => before,
        }
    }
}

/// Whether an IVHD with EFR image `efr` (types 11h and 40h) or IOMMU Feature Reporting `features`
/// (type 10h) says that its IOMMU has performance counters: PCSup in the image, or PNCounters or
/// PNBanks nonzero.
pub open spec fn has_counters(efr: Option<u64>, features: u32) -> bool {
    match efr {
        Some(efr) => regs::spec::features(efr, 0).pc_sup,
        None => features & (PN_COUNTERS | PN_BANKS) != 0,
    }
}

/// The IOMMU that block `b` describes, if it's an IVHD of type `kind`, in an IVRS with IVinfo
/// `info`.
pub open spec fn iommu(b: Block, kind: u8, info: u32) -> Option<Iommu> {
    match b {
        Block::Ivhd(h) => if h.kind == kind {
            Some(
                Iommu {
                    device_id: h.device_id,
                    capability_offset: h.capability_offset,
                    base: h.base_address,
                    flags: h.flags,
                    counters: info & EFR_SUP != 0 && has_counters(h.efr, h.features),
                    hat_dis: info & EFR_SUP != 0 && h.kind != IVHD_10H && h.features & HAT_DIS != 0,
                },
            )
        } else {
            None
        },
        _ => None,
    }
}

/// The memory that block `b` lists, if it's an IVMD that lists any: its first byte and its last.
pub open spec fn ivmd(b: Block) -> Option<Reserved> {
    match b {
        Block::Ivmd(m) => if m.length > 0 {
            Some(Reserved { base: m.start_address, last: (m.start_address + m.length - 1) as u64 })
        } else {
            None
        },
        _ => None,
    }
}

/// `iommus` are those of every IVHD of type `kind` among `blocks`, in an IVRS with IVinfo `info`,
/// and `ivmds` the memory of every IVMD that lists any, each in the blocks' order.
pub open spec fn gives(
    blocks: Seq<Block>,
    kind: u8,
    info: u32,
    iommus: Seq<Iommu>,
    ivmds: Seq<Reserved>,
) -> bool {
    &&& iommus == blocks.filter_map(|b: Block| iommu(b, kind, info))
    &&& ivmds == blocks.filter_map(|b: Block| ivmd(b))
}

/// hv can use block `b`: an IVHD's IOMMU lies on segment 0, and an IVMD's memory doesn't run past
/// the end of the address space.
pub open spec fn usable(b: Block) -> bool {
    match b {
        Block::Ivhd(h) => h.segment == 0,
        Block::Ivmd(m) => m.start_address + m.length <= 0x1_0000_0000_0000_0000,
        Block::Other { .. } => true,
    }
}

/// `ivrs` is all that hv uses of the valid IVRS at the start of `bytes`, whose bytes are `t`'s, but
/// for each DeviceID's SysMgt, of which only the bound is proved (`sysmgt::of`):
/// - its IVinfo;
/// - the IOMMU of every IVHD of the type that hv reads (`read`). Every other IVHD describes one of
///   these IOMMUs again, so that hv leaves out none;
/// - the memory of every IVMD. An IVMD of length 0 lists none.
///
/// A block of a type that hv doesn't know adds nothing here: hv skips it, whatever it describes
/// (#3047).
pub open spec fn taken(bytes: Seq<u8>, ivrs: Ivrs) -> bool {
    exists|t: &[u8]|
        {
            let blocks = blocks(t);
            &&& table_at(bytes) == Some(t@)
            &&& #[trigger] valid_ivrs(t@)
            &&& ivrs.info == spec_u32(t@, 36)
            &&& read(blocks) matches Some((_, kind)) && ivrs.kind == kind
            &&& gives(blocks, ivrs.kind, ivrs.info, ivrs.iommus@, ivrs.ivmds@)
            &&& forall|i: int|
                0 <= i < blocks.len() ==> {
                    &&& usable(#[trigger] blocks[i])
                    &&& blocks[i] matches Block::Ivhd(h) ==> described(h, ivrs.iommus@)
                }
        }
}

/// IOMMU `iommu`'s register base is nonzero and 512-KByte aligned (`regs::WINDOW_ALIGN`).
pub open spec fn aligned(iommu: Iommu) -> bool {
    iommu.base != 0 && iommu.base & 0x7_ffff == 0
}

/// IOMMUs `a` and `b` have distinct DeviceIDs and distinct register bases.
pub open spec fn apart(a: Iommu, b: Iommu) -> bool {
    a.device_id != b.device_id && a.base != b.base
}

/// Every IOMMU's register base is nonzero and 512-KByte aligned, and no two IOMMUs share a
/// DeviceID or a base.
pub open spec fn valid(iommus: Seq<Iommu>) -> bool {
    &&& forall|i: int| 0 <= i < iommus.len() ==> #[trigger] aligned(iommus[i])
    &&& forall|i: int, j: int|
        #![trigger iommus[i], iommus[j]]
        0 <= i < j < iommus.len() ==> apart(iommus[i], iommus[j])
}

/// The registers of IOMMU `iommu`: from its base, 512 KBytes where it has performance counters,
/// and 16 KBytes otherwise.
pub open spec fn window(iommu: Iommu) -> Unit {
    Unit {
        base: iommu.base,
        size: if iommu.counters {
            WINDOW_512K
        } else {
            WINDOW_16K
        },
    }
}

/// `windows[i]` holds the registers of IOMMU `iommus[i]` (`window`).
pub open spec fn paired(iommus: Seq<Iommu>, windows: Seq<Unit>) -> bool {
    &&& windows.len() == iommus.len()
    &&& forall|i: int| 0 <= i < windows.len() ==> #[trigger] windows[i] == window(iommus[i])
}

/// The registers `window` don't run past the end of the address space, and the frames that they
/// touch lie on the entry identity map, which ends at byte `identity_end`.
pub open spec fn on_identity_map(window: Unit, identity_end: u64) -> bool {
    &&& window.valid()
    &&& window.spec_frames().end() <= identity_end / 0x1000
}

/// Each IOMMU's registers lie on the entry identity map, which ends at byte `identity_end`.
pub open spec fn reachable(iommus: Seq<Iommu>, windows: Seq<Unit>, identity_end: u64) -> bool {
    &&& paired(iommus, windows)
    &&& forall|i: int|
        0 <= i < windows.len() ==> #[trigger] on_identity_map(windows[i], identity_end)
}

} // verus!
