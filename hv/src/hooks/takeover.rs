// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The takeover probe: hv brings VT-d up a second time, over units that its first start left
//! translating with their queues on, as firmware that protects memory from DMA before the OS
//! would leave them (docs/architecture/boot.md, "VT-d first").

use hv_boot::info::Frames;
use hv_iommu::regs::{Bus, GSTS, Mmio, QIE, TE};
use hv_mm::table::FrameTable;

use crate::log::info;
use crate::vtd::{self, Dmar, Vtd};

/// Logs whether each unit that `dmar` describes translates and runs a queue, and then takes the
/// units over from `vtd` with new tables and queues, through the path that takes them over from
/// firmware.
pub fn retake(vtd: &mut Vtd, dmar: &Dmar, table: &FrameTable, pool: Frames) {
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
    }
    *vtd = vtd::start(dmar, table, pool);
}
