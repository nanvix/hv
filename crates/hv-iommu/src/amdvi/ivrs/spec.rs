// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv requires of the IOMMUs that it takes from the IVRS, and of their registers.

use super::*;

verus! {

/// IOMMU `iommu`'s register base is nonzero and 512-KByte aligned: bits 18:0 clear.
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

/// `windows[i]` holds the registers of IOMMU `iommus[i]`: its base, and `WINDOW_SIZE`.
pub open spec fn paired(iommus: Seq<Iommu>, windows: Seq<Unit>) -> bool {
    &&& windows.len() == iommus.len()
    &&& forall|i: int|
        0 <= i < windows.len() ==> #[trigger] windows[i] == (Unit {
            base: iommus[i].base,
            size: WINDOW_SIZE,
        })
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
