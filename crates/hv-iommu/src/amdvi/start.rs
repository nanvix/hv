// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bringing one AMD IOMMU up at boot (docs/architecture/boot.md, "AMD-Vi first"). hv refuses an
//! IOMMU that it can't drive before it writes any of its registers. Then it quiesces it, keeps its
//! exclusion range off, points it at hv's device table, command buffer, and event log, turns it on,
//! and invalidates everything that it may have cached: firmware's entries may have carried any
//! DomainID, so only INVALIDATE_IOMMU_ALL covers them, which hv requires. `unit` returns the
//! IOMMU's registers and its command buffer once a COMPLETION_WAIT after that has finished.

use core::fmt;

use crate::amdvi::command::{self, Command};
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
    /// HATS, the host translation levels supported, is reserved, or fewer than `LEVELS`.
    Hats { levels: Option<u64> },
    /// The IOMMU doesn't support INVALIDATE_IOMMU_ALL (EFR's IASup).
    NoInvalidateAll,
    /// HTRangeIgnore is set, under which `amdvi`'s special address ranges don't apply.
    HtRangeIgnore,
    /// The window that the Extended Feature Register gives isn't the one that the IVRS gave.
    Window { efr: u64, ivrs: u64 },
    /// Firmware left the IOMMU on (IommuEn): quiescing it would open a window for DMA.
    Enabled,
    /// Its command buffer and event log didn't stop.
    Stuck,
    /// Its command buffer didn't run, or the first invalidation didn't finish.
    Queue(queue::Error),
}

/// What hv gives an IOMMU to bring it up: the bus that reaches its registers; what the IVRS says of
/// it, its window's size in bytes and whether it sets HATDis; whether its capability header reports
/// the Extended Feature Registers (EFRSup); an empty memory and a frame for its command buffer; a
/// frame for its event log; and the word to which its COMPLETION_WAITs store.
pub struct Resources<B: Bus, M: TableMem> {
    pub bus: B,
    pub window: u64,
    pub hat_dis: bool,
    pub efr_sup: bool,
    pub mem: M,
    pub frame: u64,
    pub evt_log: u64,
    pub store: Store,
}

/// An IOMMU that hv brought up: its registers, and its command buffer.
pub struct Unit<B: Bus, M: TableMem> {
    pub regs: Regs<B>,
    pub queue: Queue<M>,
}

/// Brings up the IOMMU that `res` gives. It refuses it, before it writes any register, if HATDis is
/// set, if HATS gives fewer than `LEVELS` levels, without INVALIDATE_IOMMU_ALL, with
/// HTRangeIgnore, if the EFR gives another window than the IVRS, or if firmware left it on. Then
/// it quiesces it, clears its exclusion range, writes the device table's base register for the
/// table at `dev_tab`, the command buffer's for one frame, and the event log's for one frame, turns
/// it on, starts the command buffer, and invalidates everything, waiting until a COMPLETION_WAIT
/// after the INVALIDATE_IOMMU_ALL has finished.
///
/// # Safety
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
        page_base(dev_tab),
        page_base(res.frame),
        page_base(res.evt_log),
        holds_queue(&res.mem, res.frame),
        res.store.spec_addr() & 7 == 0,
        res.store.spec_addr() < 0x10_0000_0000_0000,
    ensures
        r matches Ok(u) ==> {
            &&& u.queue.wf(u.regs.hw())
            &&& u.regs.hw().dev_tab == Some(regs::spec::dev_tab(dev_tab))
            &&& u.regs.hw().submitted.len() == 2
            &&& decode(u.regs.hw().submitted[0]) == Some(Cmd::Inv(AmdViInvalidation::All))
            &&& u.regs.hw().finished.contains(1)
        },
{
    let (window, frame, evt_log) = (res.window, res.frame, res.evt_log);
    let (mem, store) = (res.mem, res.store);
    if res.hat_dis {
        return Err(Refusal::HatDisabled);
    }
    let mut regs = Regs::new(res.bus, res.efr_sup);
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
    let efr_window = regs::window(&f);
    if efr_window != window {
        return Err(Refusal::Window { efr: efr_window, ivrs: window });
    }
    if regs.control() & IOMMU_EN != 0 {
        return Err(Refusal::Enabled);
    }
    let ghost found = regs.hw().control;
    if !regs.quiesce() {
        return Err(Refusal::Stuck);
    }
    proof {
        assert((found & !0x1005u64) & 0x1005u64 == 0) by (bit_vector);
    }
    regs.clear_exclusion();
    regs.set_dev_tab(regs::dev_tab(dev_tab));
    regs.set_cmd_buf(regs::log_base(frame, SLOTS_LOG));
    regs.set_evt_log(regs::log_base(evt_log, SLOTS_LOG));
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
    Ok(Unit { regs, queue })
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
            Refusal::NoInvalidateAll => {
                f.write_str("it doesn't support INVALIDATE_IOMMU_ALL (IASup clear)")
            },
            Refusal::HtRangeIgnore => f.write_str("it sets HTRangeIgnore"),
            Refusal::Window {
                efr,
                ivrs,
            } => write!(
                f,
                "its EFR gives a register window of {efr:#x} bytes, where its IVHD gives {ivrs:#x}"
            ),
            Refusal::Enabled => f.write_str("firmware left it enabled (IommuEn)"),
            Refusal::Stuck => f.write_str("its command buffer and event log didn't stop"),
            Refusal::Queue(error) => write!(f, "its command buffer: {error:?}"),
        }
    }
}

} // verus!
