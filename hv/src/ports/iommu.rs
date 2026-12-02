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
    /// The first frame past those that the domain maps: the frame table's limit. No frame past
    /// it is the root's RAM, so a deposit never hides one; the domain translates none of them.
    bound: u64,
}

impl RootDomain {
    /// The domain of `vtd`, which maps the root's frames below `bound`.
    pub fn new(vtd: Vtd, bound: u64) -> Self {
        RootDomain { vtd, bound }
    }
}

impl Iommu for RootDomain {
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
}
