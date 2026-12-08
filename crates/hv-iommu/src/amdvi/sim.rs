// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A simulated AMD IOMMU for host tests. Its registers hold what was last written to them, but
//! for the status register's CmdBufRun, which is set while IommuEn and CmdBufEn are, until the
//! IOMMU halts, and PerfOptEn, which a test may make stick. Its command buffer and completion
//! stores are host memory: a "physical address" is a host address. It finishes the commands up to
//! the tail pointer as soon as hv writes it, unless it's stuck, and halts at a command that hv
//! never sends.

use std::boxed::Box;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::vec::Vec;

use super::command::Command;
use super::mmio::{Bus, sealed};
use super::regs::{
    CMD_BUF, CMD_BUF_EN, CMD_BUF_RUN, CMD_TAIL, CONTROL, IOMMU_EN, PERF_OPT, PERF_OPT_EN, STATUS,
};
use super::unit::{SLOTS, Store};

#[derive(Default)]
pub struct Sim {
    regs: RefCell<BTreeMap<usize, u64>>,
    /// The entry that the IOMMU fetches next.
    pub head: Cell<u64>,
    pub stuck: Cell<bool>,
    pub halted: Cell<bool>,
    /// PerfOptEn stays set whatever hv writes.
    pub perf_opt_stuck: Cell<bool>,
    /// The commands that the IOMMU fetched, in order.
    pub fetched: RefCell<Vec<Command>>,
}

impl Sim {
    pub fn reg(&self, offset: usize) -> u64 {
        *self.regs.borrow().get(&offset).unwrap_or(&0)
    }

    fn runs(&self) -> bool {
        let on = IOMMU_EN | CMD_BUF_EN;
        self.reg(CONTROL) & on == on && !self.halted.get()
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
            STATUS if self.runs() => self.reg(STATUS) | CMD_BUF_RUN,
            _ => self.reg(offset),
        }
    }

    fn write64(&self, offset: usize, value: u64) {
        self.regs.borrow_mut().insert(offset, value);
        match offset {
            CMD_BUF => {
                self.head.set(0);
                self.regs.borrow_mut().insert(CMD_TAIL, 0);
            }
            CMD_TAIL => self.fetch(),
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
