// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's identity device domain: hv-partition's `Iommu` port over the IOMMUs that hv started
//! at boot, VT-d's units (hv-iommu's `Iommu`, `vtd::start`) or AMD-Vi's IOMMUs (hv-iommu's
//! `AmdVi`), whichever the ACPI tables list. The adapters only forward: the drivers' verified
//! contracts are the port's (docs/TRUSTED.md, "hv's root identity domain" and "hv's root identity
//! domain over AMD-Vi"), and each port relation is the relation of the vendor's model that its
//! adapter names (hv-iommu's `VtdModel` and `AmdViModel`, whose bindings docs/TRUSTED.md lists
//! among the hardware models).

use core::ops::Range;

use hv_hwspec::addr::PhysAddr;
use hv_hwspec::amdvi::AmdViRegs;
use hv_hwspec::amdvi::cache::AmdViCache;
use hv_hwspec::iotlb::VtdCache;
use hv_hwspec::vtd::VtdCaps;
use hv_iommu::amdvi::identity::{HT_END, HT_START};
use hv_iommu::amdvi::mmio::Mmio;
use hv_iommu::amdvi::platform;
use hv_iommu::amdvi::port::AmdViModel;
use hv_iommu::iommu::DmaFault;
use hv_iommu::iommu::port::VtdModel;
use hv_iommu::mem::VtdMem;
use hv_partition::ports::{Iommu, NoMemory, Timeout};
use hv_smp::lock::{TicketLock, Unconstrained};

use crate::backend::RootBackend;
use crate::hypercall::{PartitionTable, Tables};
use crate::log::error;
use crate::vtd::{self, PoolFrames, Vtd};
use crate::{amdvi, memory};

/// hv's AMD IOMMUs, translating with the root identity domain.
pub type AmdVi = platform::AmdVi<Mmio, VtdMem, PoolFrames>;

/// The root's identity domain on VT-d's units.
pub type VtdDomain = RootDomain<Vtd>;

/// The root's identity domain on AMD-Vi's IOMMUs.
pub type AmdViDomain = RootDomain<AmdVi>;

/// The frames FD_0000_0000h to FF_FFFF_FFFFh, which AMD-Vi's identity domain leaves out even below
/// its bound (hv-iommu's `identity::keep`).
const HT: Range<u64> = HT_START..HT_END;

/// The root's identity domain on every IOMMU that `driver` brought up: VT-d's units (`Vtd`) or
/// AMD-Vi's IOMMUs (`AmdVi`).
pub struct RootDomain<D> {
    driver: D,
    /// The first frame past those that the domain maps: the bound that the driver's bring-up
    /// built the identity domain with and kept (hv-iommu's `Iommu::bound`, `AmdVi::bound`), from
    /// `vtd::bound` or AMD-Vi's, both hv-mm's `FrameTable::domain_bound`: the lowest of the frame table's
    /// limit, the widest addresses that the IOMMUs and the domain's tables translate, and the end
    /// of the memory that the platform describes. The domain translates no frame past it, so no
    /// device reaches one, and hiding or revealing one changes nothing.
    bound: u64,
}

impl VtdDomain {
    /// The domain of `driver`, which maps the root's frames below the bound that it keeps.
    pub fn new(driver: Vtd) -> Self {
        let bound = driver.bound();
        RootDomain { driver, bound }
    }
}

impl AmdViDomain {
    /// The domain of `driver`, which maps the root's frames below the bound that it keeps.
    pub fn new(driver: AmdVi) -> Self {
        let bound = driver.bound();
        RootDomain { driver, bound }
    }
}

/// What hv needs of a vendor's root domain beyond the port: the partition table that holds it
/// under each backend, and how it logs the vendor's faults.
pub trait VendorDomain: Iommu + Sized + 'static {
    /// Whether the domain is AMD-Vi's, whose partition tables are `Tables::amdvi`.
    const AMDVI: bool;

    /// Backend `K`'s partition table over this domain, among `tables`, the backend's.
    fn table<K: RootBackend>(
        tables: &'static Tables<K>,
    ) -> &'static TicketLock<Option<PartitionTable<K, Self>>, Unconstrained>;

    /// Logs `fault`, which an IOMMU recorded (`Iommu::next_fault`).
    fn log(fault: Self::Fault);
}

impl VendorDomain for VtdDomain {
    const AMDVI: bool = false;

    fn table<K: RootBackend>(
        tables: &'static Tables<K>,
    ) -> &'static TicketLock<Option<PartitionTable<K, Self>>, Unconstrained> {
        &tables.vtd
    }

    fn log(fault: DmaFault) {
        vtd::log(fault);
    }
}

impl VendorDomain for AmdViDomain {
    const AMDVI: bool = true;

    fn table<K: RootBackend>(
        tables: &'static Tables<K>,
    ) -> &'static TicketLock<Option<PartitionTable<K, Self>>, Unconstrained> {
        &tables.amdvi
    }

    fn log(fault: platform::Fault) {
        amdvi::log(fault);
    }
}

impl Iommu for VtdDomain {
    type Fault = DmaFault;

    /// A unit's capabilities, and the address of the root table that it translates with, as
    /// hv-hwspec's `vtd` and `iotlb` read them (hv-iommu's `Iommu::unit_caps`).
    type Caps = (VtdCaps, PhysAddr);

    /// What a unit caches, as hv-hwspec's `iotlb` models it.
    type Cache = VtdCache;

    /// VT-d's model, whose relations are hv-iommu's `iommu::port`'s.
    type Model = VtdModel;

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
        self.driver.hide(frame).map_err(|_| NoMemory)
    }

    fn reveal(&mut self, frame: u64) {
        if frame < self.bound {
            self.driver.reveal(frame);
        }
    }

    fn drain(&mut self) -> Result<(), Timeout> {
        self.driver.drain().map_err(|_| Timeout)
    }

    fn next_fault(&mut self) -> Option<Self::Fault> {
        self.driver.next_fault()
    }
}

impl AmdViDomain {
    /// Whether the domain maps frame `frame`: below its bound, and outside FD_0000_0000h to
    /// FF_FFFF_FFFFh, which no device reaches as memory.
    fn maps(&self, frame: u64) -> bool {
        frame < self.bound && !HT.contains(&frame)
    }
}

impl Iommu for AmdViDomain {
    /// A report from an IOMMU's event log: an event that it logged, or that it dropped events
    /// (hv-iommu's `platform::Fault`).
    type Fault = platform::Fault;

    /// An IOMMU's registers, as hv-hwspec's `amdvi` reads them: AMD-Vi's ghost registers
    /// (hv-iommu's `AmdVi::hw`), which pin what hv programs and leave the rest free.
    type Caps = AmdViRegs;

    /// What an IOMMU caches, as hv-hwspec's `amdvi::cache` models it.
    type Cache = AmdViCache;

    /// AMD-Vi's model, whose relations are hv-hwspec's `amdvi::cache`'s at an IOMMU's registers.
    type Model = AmdViModel;

    /// An IOMMU may cache the walk that faulted on a hidden frame (§2.1.3), and fault a device's
    /// DMA to it until its next invalidation, so the calls that reveal frames drain.
    const REVEAL_DRAINS: bool = true;

    /// The boot pool's frames: the device table and the domain's tables come from the domain's
    /// `vtd::PoolFrames`, which takes them from the boot pool, the hides' too.
    fn reserve_span(&self) -> (u64, u64) {
        memory::pool_span()
    }

    fn hide(&mut self, frame: u64) -> Result<(), NoMemory> {
        if !self.maps(frame) {
            return Ok(());
        }
        self.driver.hide(frame).map_err(|_| NoMemory)
    }

    fn reveal(&mut self, frame: u64) {
        if self.maps(frame) {
            self.driver.reveal(frame);
        }
    }

    /// A failed drain may not have invalidated, so hv-partition stops hv: the glue logs the IOMMU
    /// first.
    fn drain(&mut self) -> Result<(), Timeout> {
        self.driver.drain().map_err(|failed| {
            error!(
                "AMD-Vi: the drain of IOMMU {} failed ({:?})",
                failed.iommu, failed.error
            );
            Timeout
        })
    }

    fn next_fault(&mut self) -> Option<Self::Fault> {
        self.driver.next_fault()
    }
}
