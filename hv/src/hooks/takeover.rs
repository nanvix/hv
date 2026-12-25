// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The takeover probe: hv brings VT-d up a second time, over units that its first start left
//! translating with their queues on, as firmware that protects memory from DMA before the OS
//! would leave them (docs/architecture/boot.md, "VT-d first").

use hv_boot::info::Frames;
use hv_boot::regions::Region;
#[cfg(feature = "test-queue-stays-on")]
use hv_iommu::descriptor;
use hv_iommu::regs::{Bus, GSTS, Mmio, QIE, TE};
#[cfg(feature = "test-queue-stays-on")]
use hv_iommu::regs::{IQA, IQT};
use hv_mm::table::FrameTable;
use hv_smp::startup::InitSent;

use crate::log::info;
use crate::vtd::{self, Dmar, Vtd};

/// Logs whether each unit that `dmar` describes translates and runs a queue, and then takes the
/// units over from `vtd` with new tables and queues, through the path that takes them over from
/// firmware, with the memory map's `regions`, and with the INIT that hv `sent`.
pub fn retake(
    vtd: &mut Vtd,
    sent: InitSent,
    dmar: &Dmar,
    table: &FrameTable,
    regions: &[Region],
    pool: Frames,
) {
    for window in &dmar.windows {
        let base = window.base;
        // SAFETY: test hook: the unit's registers are on the entry identity map, and reading
        // GSTS_REG has no side effect. The driver in `vtd` doesn't run meanwhile.
        let status = unsafe { Mmio::new(base as usize) }.read32(GSTS);
        info!(
            "takeover probe: the unit at {base:#x} translates: {}, runs a queue: {}",
            status & TE != 0,
            status & QIE != 0
        );
        #[cfg(feature = "test-queue-stays-on")]
        end_without_a_wait(base);
    }
    *vtd = vtd::start(sent, dmar, table, regions, pool);
}

/// Submits a global IOTLB invalidation with no wait after it to the queue of the unit whose
/// registers are at `base`, as firmware might leave its queue: QEMU's unit then keeps it on.
#[cfg(feature = "test-queue-stays-on")]
fn end_without_a_wait(base: u64) {
    // SAFETY: test hook: as in `retake`. hv's queue is one page of 128-bit descriptors in the
    // boot pool, on the entry identity map, and the unit has completed every descriptor in it.
    let mmio = unsafe { Mmio::new(base as usize) };
    let tail = mmio.read64(IQT);
    let slot = (mmio.read64(IQA) & !0xfff) + tail;
    let d = descriptor::iotlb_global();
    // SAFETY: as above; the slot at the tail holds no descriptor that the unit may fetch.
    unsafe {
        core::ptr::write_volatile(slot as *mut u64, d.lo);
        core::ptr::write_volatile((slot + 8) as *mut u64, d.hi);
    }
    mmio.write64(IQT, (tail + 16) & 0xff0);
    info!("takeover probe: the unit at {base:#x} runs a queue that ends without a wait");
}
