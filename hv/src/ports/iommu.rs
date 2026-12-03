// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's identity device domain: hv-partition's `Iommu` port over hv-iommu's `Iommu`, which
//! hv started at boot (`vtd::start`). The adapter only forwards: the `Iommu`'s verified contracts
//! are the port's (docs/TRUSTED.md, "hv wiring").

use hv_partition::ports::{Iommu, NoMemory, Timeout};

use crate::vtd::Vtd;

/// The root's identity domain on every VT-d unit.
pub struct RootDomain {
    vtd: Vtd,
    /// The first frame past those that the domain maps: the identity domain's bound, the frame
    /// table's limit capped by the units' address width (`vtd::bound`). The domain translates no
    /// frame past it, so no device reaches one, and hiding or revealing one changes nothing.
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
    // Until hv-iommu takes the units' fault records (vtd-iommu/fault-drain), the adapter has none
    // to give: boot's `vtd::log_faults` still logs those recorded before the root ran.
    type Fault = core::convert::Infallible;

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
        None
    }
}
