// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's identity device domain: hv-partition's `Iommu` port over hv-iommu's `Iommu`, which
//! hv started at boot (`vtd::start`). The adapter only forwards: the `Iommu`'s verified contracts
//! are the port's (docs/TRUSTED.md, "hv wiring").

use hv_hwspec::addr::PhysAddr;
use hv_hwspec::iotlb::VtdCache;
use hv_hwspec::vtd::VtdCaps;
use hv_iommu::iommu::DmaFault;
use hv_partition::ports::{Iommu, NoMemory, Timeout};

use crate::memory;
use crate::vtd::Vtd;

/// The root's identity domain on every VT-d unit.
pub struct RootDomain {
    vtd: Vtd,
    /// The first frame past those that the domain maps: the identity domain's bound (`vtd::bound`,
    /// hv-mm's `FrameTable::domain_bound`), the lowest of the frame table's limit, the widest
    /// addresses that the units and the domain's tables translate, and the end of the memory that
    /// the platform describes. The domain translates no frame past it, so no device reaches one,
    /// and hiding or revealing one changes nothing.
    bound: u64,
}

impl RootDomain {
    /// The domain of `vtd`, which maps the root's frames below `bound`, the bound that `vtd::start`
    /// gave it.
    pub fn new(vtd: Vtd, bound: u64) -> Self {
        RootDomain { vtd, bound }
    }
}

impl Iommu for RootDomain {
    type Fault = DmaFault;

    /// A unit's capabilities, and the address of the root table that it translates with, as
    /// hv-hwspec's `vtd` and `iotlb` read them (hv-iommu's `Iommu::unit_caps`).
    type Caps = (VtdCaps, PhysAddr);

    /// What a unit caches, as hv-hwspec's `iotlb` models it.
    type Cache = VtdCache;

    /// hv's units cache no absent translation (`CAP_REG.CM` = 0, which `vtd::start` requires), so
    /// a revealed frame leaves no cached fault behind, and reveals don't drain.
    const REVEAL_DRAINS: bool = false;

    /// The boot pool's frames: `vtd::start` took the units' root and context tables and the
    /// domain's root from the boot pool, and the domain takes the tables that its hides split from
    /// it too (`vtd::PoolFrames`).
    fn reserve_span(&self) -> (u64, u64) {
        memory::pool_span()
    }

    fn hide(&mut self, frame: u64) -> Result<(), NoMemory> {
        if frame >= self.bound {
            return Ok(());
        }
        self.vtd.hide(frame).map_err(|_| NoMemory)
    }

    fn reveal(&mut self, frame: u64) {
        if frame < self.bound {
            self.vtd.reveal(frame);
        }
    }

    fn drain(&mut self) -> Result<(), Timeout> {
        self.vtd.drain().map_err(|_| Timeout)
    }

    fn next_fault(&mut self) -> Option<Self::Fault> {
        self.vtd.next_fault()
    }
}
