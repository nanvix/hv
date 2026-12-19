// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bringing one AMD IOMMU up at boot (docs/architecture/boot.md, "AMD-Vi first"). hv refuses an
//! IOMMU that it can't drive before it writes any of its registers. Then it quiesces it, keeps its
//! exclusion range and PerfOptEn off, points it at hv's device table, command buffer, and event
//! log, turns it on, and invalidates everything that it may have cached: firmware's entries may
//! have carried any DomainID, so only INVALIDATE_IOMMU_ALL covers them, which hv requires. `unit`
//! returns the IOMMU's registers, its command buffer, and its event log once a COMPLETION_WAIT
//! after that has finished.

use core::fmt;

use crate::amdvi::command::{self, Command};
use crate::amdvi::events::Log;
use crate::amdvi::mmio::Bus;
use crate::amdvi::queue::{self, Queue};
use crate::amdvi::regs::{self, IOMMU_EN};
use crate::amdvi::unit::{Regs, SLOTS_LOG, Store};
use hv_paging::mem::TableMem;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::amdvi::command::spec::{Cmd, decode};
#[cfg(verus_only)]
use crate::amdvi::regs::spec::page_base;
#[cfg(verus_only)]
use crate::amdvi::unit::spec::{holds_queue, lemma_turned_on};
#[cfg(verus_only)]
use hv_hwspec::amdvi::cache::AmdViInvalidation;

#[cfg(test)]
mod tests;

verus! {

/// The fewest host translation levels that hv's identity domain needs: its tables have 4.
pub const LEVELS: u64 = 4;

/// Why hv refuses an IOMMU, or couldn't bring it up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The IVHD's IOMMU Attributes set HATDis (Tables 98 and 102): the IOMMU doesn't translate
    /// through host tables, so a device table entry that names a root would be illegal.
    HatDisabled,
    /// HATS (EFR bits 11:10) is the reserved encoding 11b. Its other encodings give 4 to 6 levels,
    /// and hv checks for the `LEVELS` that the identity domain's tables need all the same.
    Hats { levels: Option<u64> },
    /// The IOMMU doesn't support INVALIDATE_IOMMU_ALL (EFR's IASup), or has no Extended Feature
    /// Registers (its capability header's EFRSup), which `Regs` reads as no feature.
    NoInvalidateAll,
    /// HTRangeIgnore is set, under which `amdvi`'s special address ranges don't apply.
    HtRangeIgnore,
    /// It reports the virtualized IOMMU (EFR's vIommuSup), but its function's capability list
    /// holds none of the IOMMU's vendor-specific blocks, where the vIOMMU's MMIO regions are
    /// placed (§3.3): hv couldn't keep them from the root.
    Viommu,
    /// The window that the Extended Feature Register gives isn't the one that the IVRS gave.
    Window { efr: u64, ivrs: u64 },
    /// Firmware left the IOMMU on (IommuEn): quiescing it would open a window for DMA.
    Enabled,
    /// Its command buffer and event log didn't stop.
    Stuck,
    /// Its PerfOptEn still read set once hv had cleared it, so privileged integrated devices
    /// could reach memory without it (§3.4.9).
    PerfOpt,
    /// Its command buffer didn't run, or the first invalidation didn't finish.
    Queue(queue::Error),
}

/// What hv gives an IOMMU to bring it up: its registers, which `Regs::new` took over; what the IVRS
/// says of it, its window's size in bytes and whether it sets HATDis; whether its function's
/// capability list holds one of the IOMMU's vendor-specific blocks (`viommu::find`), whose
/// regions hv's glue keeps from the root; a memory that holds its command buffer's frame, and that
/// frame; its event log, in a frame of its own, as hv reads it; and the word to which its
/// COMPLETION_WAITs store.
pub struct Resources<B: Bus, M: TableMem> {
    pub regs: Regs<B>,
    pub window: u64,
    pub hat_dis: bool,
    pub viommu: bool,
    pub mem: M,
    pub frame: u64,
    pub log: Log,
    pub store: Store,
}

/// An IOMMU that hv brought up: its registers, its command buffer, and its event log.
pub struct Unit<B: Bus, M: TableMem> {
    pub regs: Regs<B>,
    pub queue: Queue<M>,
    pub log: Log,
}

/// Checks, without writing any register, that hv can drive the IOMMU whose registers are `regs`,
/// whose IVHD gives it a window of `window` bytes, and sets HATDis if `hat_dis`, and whose
/// function's capability list holds one of the IOMMU's vendor-specific blocks if `viommu`. It
/// refuses it if HATDis is set, if HATS is reserved, without INVALIDATE_IOMMU_ALL, with
/// HTRangeIgnore, if it reports the vIOMMU without such a block, if the EFR gives another window
/// than the IVRS, or if firmware left it on. `unit` checks again, so that AMD-Vi's `start` can
/// check every IOMMU before it brings any up, as VT-d's checks every unit.
pub fn check<B: Bus>(regs: &Regs<B>, window: u64, hat_dis: bool, viommu: bool) -> (r: Result<
    (),
    Refusal,
>)
    ensures
        r is Ok ==> {
            &&& (regs.hw().features.hats_levels matches Some(levels) && levels >= LEVELS)
            &&& regs.hw().features.ia_sup
            &&& !regs.hw().features.ht_range_ignore
            &&& (regs.hw().features.viommu_sup ==> viommu)
            &&& regs.hw().control & IOMMU_EN == 0
        },
{
    if hat_dis {
        return Err(Refusal::HatDisabled);
    }
    let f = regs.features();
    match f.hats_levels {
        Some(levels) if levels >= LEVELS => {},
        levels => return Err(Refusal::Hats { levels }),
    }
    if !f.ia_sup {
        return Err(Refusal::NoInvalidateAll);
    }
    if f.ht_range_ignore {
        return Err(Refusal::HtRangeIgnore);
    }
    if f.viommu_sup && !viommu {
        return Err(Refusal::Viommu);
    }
    let efr_window = regs::window(&f);
    if efr_window != window {
        return Err(Refusal::Window { efr: efr_window, ivrs: window });
    }
    if regs.control() & IOMMU_EN != 0 {
        return Err(Refusal::Enabled);
    }
    Ok(())
}

/// Brings up the IOMMU that `res` gives. It refuses it, before it writes any register, as `check`
/// does, with `res.viommu`. Then it quiesces it, clears its exclusion range, and where it has the
/// register (PerfOptSup), PerfOptEn, refusing it if PerfOptEn then reads set, writes the device
/// table's base register for the table at `dev_tab`, the command buffer's for one frame, and the
/// event log's for `res.log`'s frame, turns it on, starts the command buffer, and invalidates
/// everything, waiting until a COMPLETION_WAIT after the INVALIDATE_IOMMU_ALL has finished. The
/// IOMMU then translates, with its exclusion range and PerfOptEn off and the control register's
/// features that hv doesn't use off, as A8's proof needs.
///
/// # Safety
///
/// `res.regs` reach the registers of the IOMMU that the IVHD describes, at the IVHD's base: hv's
/// glue has checked the capability block's lock there, or written the base with Enable (Capability
/// Offset 04h), so that the window decodes. A window that doesn't decode reads all ones, which
/// `check` refuses.
///
/// As `queue::start`'s and `queue::invalidate`'s: `Store::new` set the store up for this IOMMU's
/// COMPLETION_WAITs alone, and dropping the memory frees no frame that the IOMMU may still fetch.
/// The device table at `dev_tab` and the event log's frame are hv's, which the IOMMU reads and
/// writes coherently, and they stay theirs for as long as it may use them.
pub unsafe fn unit<B: Bus, M: TableMem>(res: Resources<B, M>, dev_tab: u64) -> (r: Result<
    Unit<B, M>,
    Refusal,
>)
    requires
        res.regs.hw().submitted.len() == 0,
        page_base(dev_tab),
        page_base(res.frame),
        page_base(res.log.spec_addr()),
        holds_queue(&res.mem, res.frame),
        res.store.spec_addr() & 7 == 0,
        res.store.spec_addr() < 0x10_0000_0000_0000,
    ensures
        r matches Ok(u) ==> {
            &&& u.queue.wf(u.regs.hw())
            &&& (u.regs.hw().features.hats_levels matches Some(levels) && levels >= LEVELS)
            &&& u.regs.hw().features.ia_sup
            &&& !u.regs.hw().features.ht_range_ignore
            &&& u.regs.hw().excl_clear
            &&& (u.regs.hw().features.perf_opt_sup ==> u.regs.hw().perf_opt_clear)
            &&& u.regs.hw().control & regs::CONTROL_ON == regs::CONTROL_ON
            &&& u.regs.hw().control & regs::CONTROL_OFF == 0
            &&& u.regs.hw().dev_tab == Some(regs::spec::dev_tab(dev_tab))
            &&& u.regs.hw().evt_log == Some(regs::spec::log_base(res.log.spec_addr(), SLOTS_LOG))
            &&& u.log == res.log
            &&& u.regs.hw().submitted.len() == 2
            &&& decode(u.regs.hw().submitted[0]) == Some(Cmd::Inv(AmdViInvalidation::All))
            &&& decode(u.regs.hw().submitted[1]) matches Some(Cmd::Wait { .. })
            &&& u.regs.hw().finished.contains(1)
        },
{
    let mut regs = res.regs;
    let (window, frame, log) = (res.window, res.frame, res.log);
    let (mem, store) = (res.mem, res.store);
    check(&regs, window, res.hat_dis, res.viommu)?;
    let ghost found = regs.hw().control;
    if !regs.quiesce() {
        return Err(Refusal::Stuck);
    }
    proof {
        assert((found & !0x1005u64) & 0x1005u64 == 0) by (bit_vector);
    }
    regs.clear_exclusion();
    if regs.features().perf_opt_sup && !regs.clear_perf_opt() {
        return Err(Refusal::PerfOpt);
    }
    regs.set_dev_tab(regs::dev_tab(dev_tab));
    regs.set_cmd_buf(regs::log_base(frame, SLOTS_LOG));
    regs.set_evt_log(regs::log_base(log.addr(), SLOTS_LOG));
    let ghost read = regs.hw().control;
    regs.turn_on();
    proof {
        lemma_turned_on(read);
    }
    // SAFETY: the caller vouches for the store and for `mem`, as `queue::start` asks.
    let mut queue = match unsafe { queue::start(&regs, mem, frame, store) } {
        Ok(queue) => queue,
        Err(e) => return Err(Refusal::Queue(e)),
    };
    let all: [Command; 1] = [command::all()];
    // SAFETY: `regs` are the registers that `queue::start` started `queue` with.
    match unsafe { queue::invalidate(&mut regs, &mut queue, all.as_slice()) } {
        Ok(()) => {},
        Err(e) => return Err(Refusal::Queue(e)),
    }
    proof {
        assert(regs.hw().submitted.take(1)[0] == regs.hw().submitted[0]);
    }
    Ok(Unit { regs, queue, log })
}

/// The line that hv logs when it refuses an IOMMU, after "hv: error: " and the IOMMU's name. Verus
/// has no model of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refusal::HatDisabled => {
                f.write_str("its IVHD sets HATDis, so it doesn't translate through host tables")
            },
            Refusal::Hats {
                levels: Some(levels),
            } => write!(
                f,
                "its HATS gives {levels} host translation levels, fewer than the {LEVELS} that hv \
                 needs"
            ),
            Refusal::Hats { levels: None } => f.write_str("its HATS is the reserved encoding 11b"),
            Refusal::NoInvalidateAll => f.write_str(
                "it doesn't report INVALIDATE_IOMMU_ALL (IASup, or EFRSup in its capability \
                 header, clear)",
            ),
            Refusal::HtRangeIgnore => f.write_str("it sets HTRangeIgnore"),
            Refusal::Viommu => f.write_str(
                "it reports the vIOMMU (vIommuSup), but its function has no vIOMMU block to say \
                 where the vIOMMU's MMIO regions lie",
            ),
            Refusal::Window {
                efr,
                ivrs,
            } => write!(
                f,
                "its EFR gives a register window of {efr:#x} bytes, where its IVHD gives {ivrs:#x}"
            ),
            Refusal::Enabled => f.write_str("firmware left it enabled (IommuEn)"),
            Refusal::Stuck => f.write_str("its command buffer and event log didn't stop"),
            Refusal::PerfOpt => f.write_str(
                "its PerfOptEn, with which privileged integrated devices bypass it, stays set",
            ),
            Refusal::Queue(error) => write!(f, "its command buffer: {error:?}"),
        }
    }
}

} // verus!
