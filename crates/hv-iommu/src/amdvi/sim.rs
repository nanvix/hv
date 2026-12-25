// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A simulated AMD IOMMU for host tests. Its registers hold what was last written to them, but
//! for the status register, whose bits hv writes 1 to clear, but for the read-only CmdBufRun,
//! which is set while IommuEn and CmdBufEn are, until the IOMMU halts, and EventLogRun, set while
//! IommuEn and EventLogEn are, until the event log overflows; and PerfOptEn, which a test may make
//! stick. EventLogEn's change from 0 to 1 restarts the event log, but leaves EventOverflow for hv
//! to clear. Its command buffer, event log, and completion stores are host memory: a "physical
//! address" is a host address. It finishes the commands up to the tail pointer as soon as hv
//! writes it, unless it's stuck, and halts at a command that hv never sends. A test logs events,
//! which the IOMMU writes at the event log's tail, at once or just before hv next reads the status
//! register. Its PCI function's configuration space holds what a test wrote there, and 0 elsewhere.

use std::boxed::Box;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::vec::Vec;

use super::command::Command;
use super::mmio::{Bus, sealed};
use super::regs::{
    CMD_BUF, CMD_BUF_EN, CMD_BUF_RUN, CMD_TAIL, CONTROL, EVENT_LOG_EN, EVENT_LOG_INT,
    EVENT_LOG_RUN, EVENT_OVERFLOW, EVT_HEAD, EVT_LOG, EVT_TAIL, IOMMU_EN, PERF_OPT, PERF_OPT_EN,
    STATUS,
};
use super::unit::{SLOTS, Store};
use super::viommu::Config;

#[derive(Default)]
pub struct Sim {
    regs: RefCell<BTreeMap<usize, u64>>,
    /// The function's configuration space, by the offsets of its doublewords.
    pub config: RefCell<BTreeMap<u16, u32>>,
    /// The entry that the IOMMU fetches next.
    pub head: Cell<u64>,
    pub stuck: Cell<bool>,
    pub halted: Cell<bool>,
    /// PerfOptEn stays set whatever hv writes.
    pub perf_opt_stuck: Cell<bool>,
    /// The commands that the IOMMU fetched, in order.
    pub fetched: RefCell<Vec<Command>>,
    /// The event log overflowed, and logs nothing until EventLogEn turns on again, and
    /// EventOverflow is clear (§2.5.1).
    pub evt_stopped: Cell<bool>,
    /// EventLogRun stays set whatever hv writes.
    pub evt_run_stuck: Cell<bool>,
    /// Another device answers hv's reads of the control register, with zeros, as one could whose
    /// BAR the root moved over the IOMMU's registers. hv's writes still reach the IOMMU.
    pub control_covered: Cell<bool>,
    /// Events that the IOMMU logs just before hv next reads the status register, as `log_event`
    /// logs them.
    pub before_status: RefCell<Vec<(u64, u64)>>,
}

impl Sim {
    pub fn reg(&self, offset: usize) -> u64 {
        *self.regs.borrow().get(&offset).unwrap_or(&0)
    }

    /// Sets `bits` in the status register, as the IOMMU would.
    pub fn set_status(&self, bits: u64) {
        let status = self.reg(STATUS) | bits;
        self.regs.borrow_mut().insert(STATUS, status);
    }

    /// Logs the event whose entry is `lo` and `hi`, as the IOMMU does (§2.5): it writes the entry
    /// at the tail, then moves the tail past it, unless every entry of the log but one is unread,
    /// in which case it drops the event, sets EventOverflow, and stops logging. It logs nothing
    /// while logging is off, stopped, or overflowed.
    pub fn log_event(&self, lo: u64, hi: u64) {
        if !self.logs() || self.reg(STATUS) & EVENT_OVERFLOW != 0 {
            return;
        }
        let log = self.reg(EVT_LOG);
        let len = 1u64 << ((log >> 56) & 0xf);
        let head = (self.reg(EVT_HEAD) >> 4) & 0x7fff;
        let tail = (self.reg(EVT_TAIL) >> 4) & 0x7fff;
        let next = (tail + 1) % len;
        if next == head {
            self.set_status(EVENT_OVERFLOW);
            self.evt_stopped.set(true);
            return;
        }
        let at = ((log & 0x000f_ffff_ffff_f000) + 16 * tail) as *mut u64;
        // SAFETY: tests put the event log in host memory that they own, at its address.
        unsafe {
            at.write_volatile(lo);
            at.add(1).write_volatile(hi);
        }
        self.regs.borrow_mut().insert(EVT_TAIL, next << 4);
        self.set_status(EVENT_LOG_INT);
    }

    fn runs(&self) -> bool {
        let on = IOMMU_EN | CMD_BUF_EN;
        self.reg(CONTROL) & on == on && !self.halted.get()
    }

    fn logs(&self) -> bool {
        let on = IOMMU_EN | EVENT_LOG_EN;
        self.reg(CONTROL) & on == on && !self.evt_stopped.get()
    }

    fn fetch(&self) {
        let base = self.reg(CMD_BUF) & 0x000f_ffff_ffff_f000;
        let tail = (self.reg(CMD_TAIL) >> 4) & 0x7fff;
        while self.runs() && !self.stuck.get() && self.head.get() != tail {
            let at = (base + 16 * self.head.get()) as *const u64;
            // SAFETY: tests put the command buffer in host memory that they own, at its address.
            let c = unsafe {
                Command {
                    lo: at.read_volatile(),
                    hi: at.add(1).read_volatile(),
                }
            };
            match c.lo >> 60 {
                1 => {
                    assert_eq!(c.lo & 7, 1, "COMPLETION_WAIT {c:x?} without a store");
                    // SAFETY: as for the command buffer.
                    unsafe { ((c.lo & 0x000f_ffff_ffff_fff8) as *mut u64).write_volatile(c.hi) }
                }
                2 | 3 | 8 => {}
                // An ILLEGAL_COMMAND_ERROR: the head stays at the command.
                _ => return self.halted.set(true),
            }
            self.fetched.borrow_mut().push(c);
            self.head.set((self.head.get() + 1) % SLOTS);
        }
    }
}

impl sealed::Sealed for &Sim {}

impl Bus for &Sim {
    fn read64(&self, offset: usize) -> u64 {
        match offset {
            STATUS => {
                for (lo, hi) in self.before_status.take() {
                    self.log_event(lo, hi);
                }
                let cmd = if self.runs() { CMD_BUF_RUN } else { 0 };
                let evt = if self.logs() || self.evt_run_stuck.get() {
                    EVENT_LOG_RUN
                } else {
                    0
                };
                self.reg(STATUS) | cmd | evt
            }
            CONTROL if self.control_covered.get() => 0,
            _ => self.reg(offset),
        }
    }

    fn write64(&self, offset: usize, value: u64) {
        match offset {
            STATUS => {
                // The Run bits are read-only: a write of 1 clears only the others.
                let status = self.reg(STATUS) & !(value & !(CMD_BUF_RUN | EVENT_LOG_RUN));
                self.regs.borrow_mut().insert(STATUS, status);
            }
            CONTROL => {
                let before = self.reg(CONTROL);
                self.regs.borrow_mut().insert(CONTROL, value);
                // EventLogEn turning on, with IommuEn, restarts the log (MMIO 0018h). The
                // simulator leaves EventOverflow for software to clear, as §2.5.1's procedure
                // does, where hardware clears it too: a restart without the clear shows.
                let on = IOMMU_EN | EVENT_LOG_EN;
                if value & on == on && before & EVENT_LOG_EN == 0 {
                    self.evt_stopped.set(false);
                }
            }
            _ => {
                self.regs.borrow_mut().insert(offset, value);
            }
        }
        match offset {
            CMD_BUF => {
                self.head.set(0);
                self.regs.borrow_mut().insert(CMD_TAIL, 0);
            }
            CMD_TAIL => self.fetch(),
            EVT_LOG => {
                self.regs.borrow_mut().insert(EVT_HEAD, 0);
                self.regs.borrow_mut().insert(EVT_TAIL, 0);
            }
            _ => {}
        }
    }

    fn read32(&self, offset: usize) -> u32 {
        self.reg(offset) as u32
    }

    fn write32(&self, offset: usize, value: u32) {
        let stuck = if offset == PERF_OPT && self.perf_opt_stuck.get() {
            PERF_OPT_EN
        } else {
            0
        };
        self.regs
            .borrow_mut()
            .insert(offset, u64::from(value | stuck));
    }
}

impl Config for Sim {
    fn read(&self, offset: u16) -> u32 {
        assert!(
            offset.is_multiple_of(4) && offset < 0x100,
            "no doubleword at {offset:#x} that the ports reach"
        );
        *self.config.borrow().get(&offset).unwrap_or(&0)
    }
}

/// A completion store word in host memory, which isn't 0 yet. It's never freed, so that no store
/// that names it, and no COMPLETION_WAIT that a test left pending, outlives it.
pub struct Word(*mut u64);

impl Word {
    pub fn alloc() -> Word {
        Word(Box::leak(Box::new(u64::MAX)))
    }

    pub fn addr(&self) -> u64 {
        self.0 as u64
    }

    pub fn store(&self) -> Store {
        // SAFETY: the word is host memory, which is never freed, and the tests name it only in the
        // COMPLETION_WAITs that they hand one IOMMU through one set of registers from now on.
        unsafe { Store::new(self.0 as usize, self.addr()) }
    }

    pub fn get(&self) -> u64 {
        // SAFETY: `alloc` allocated the word, which is never freed.
        unsafe { self.0.read_volatile() }
    }
}
