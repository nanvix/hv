// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv requires of the IOMMUs that it takes from the IVRS, and of their registers.

use super::*;

verus! {

/// IVHD `h` describes IOMMU `iommu`: it gives the same DeviceID and capability offset, since one
/// function may hold several IOMMUs (§3.1), and the same register base.
pub open spec fn describes(h: Ivhd, iommu: Iommu) -> bool {
    &&& h.device_id == iommu.device_id
    &&& h.capability_offset == iommu.capability_offset
    &&& h.base_address == iommu.base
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
