// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A simulated remapping unit for host tests, with the capabilities of QEMU's intel-iommu
//! (docs/nested-probe.md). It completes each command at once, unless it's stuck, and has QEMU's
//! one fault-recording register.

use std::cell::{Cell, RefCell};
use std::vec::Vec;

use super::*;

/// The DMAR's Host Address Width, VER_REG, CAP_REG, and ECAP_REG of QEMU's intel-iommu.
pub const QEMU_HAW_FIELD: u8 = 47;

pub const QEMU_VER: u32 = 0x10;

pub const QEMU_CAP: u64 = 0x80d2_008c_222f_0606;

pub const QEMU_ECAP: u64 = 0xf42;

/// QEMU's fault-recording register (CAP_REG.FRO).
pub const QEMU_FRCD: usize = 0x220;

/// FSTS_REG.PPF.
const PPF: u32 = 1 << 1;

#[derive(Default)]
pub struct Sim {
    pub gsts: Cell<u32>,
    pub rtaddr: Cell<u64>,
    /// The root table that the unit translates with.
    pub rta: Cell<u64>,
    /// The unit leaves every command in progress.
    pub stuck: Cell<bool>,
    /// The values written to GCMD_REG, in order.
    pub commands: RefCell<Vec<u32>>,
    pub fsts: Cell<u32>,
    /// The fault-recording register: its low and high halves.
    pub frcd: Cell<(u64, u64)>,
}

impl Sim {
    /// Records a fault from the requester in `hi`'s bits 15:0, as QEMU does: it drops the fault
    /// while FSTS_REG.PFO is set, or while the record holds a fault from the same requester; it
    /// sets PFO if the record holds another requester's fault; and otherwise it fills the record
    /// and sets FSTS_REG.PPF.
    pub fn record_fault(&self, lo: u64, hi: u64) {
        let (_, held) = self.frcd.get();
        let pending = held >> 63 != 0;
        if self.fsts.get() & PFO != 0 || pending && held & 0xffff == hi & 0xffff {
            return;
        }
        if pending {
            self.fsts.set(self.fsts.get() | PFO);
        } else {
            self.frcd.set((lo, hi | 1 << 63));
            self.fsts.set(self.fsts.get() | PPF);
        }
    }
}

impl sealed::Sealed for &Sim {}

impl Bus for &Sim {
    fn read32(&self, offset: usize) -> u32 {
        match offset {
            VER => QEMU_VER,
            GSTS => self.gsts.get(),
            FSTS => self.fsts.get(),
            _ => panic!("32-bit read of {offset:#x}"),
        }
    }

    fn read64(&self, offset: usize) -> u64 {
        match offset {
            CAP => QEMU_CAP,
            ECAP => QEMU_ECAP,
            QEMU_FRCD => self.frcd.get().0,
            o if o == QEMU_FRCD + 8 => self.frcd.get().1,
            _ => panic!("64-bit read of {offset:#x}"),
        }
    }

    fn write32(&self, offset: usize, value: u32) {
        match offset {
            GCMD => self.command(value),
            FSTS => self.fsts.set(self.fsts.get() & !(value & PFO)),
            o if o == QEMU_FRCD + 12 => {
                assert_eq!(value, 1 << 31, "FRCD write {value:#x}");
                let (lo, hi) = self.frcd.get();
                self.frcd.set((lo, hi & !(1 << 63)));
                self.fsts.set(self.fsts.get() & !PPF);
            }
            _ => panic!("32-bit write of {offset:#x}"),
        }
    }

    fn write64(&self, offset: usize, value: u64) {
        assert_eq!(offset, RTADDR, "64-bit write of {offset:#x}");
        self.rtaddr.set(value);
    }
}

impl Sim {
    fn command(&self, value: u32) {
        self.commands.borrow_mut().push(value);
        let status = self.gsts.get();
        let changed = (value ^ status) & ENABLES;
        let srtp = value & SRTP != 0;
        assert_eq!(
            value & !(ENABLES | SRTP),
            0,
            "GCMD {value:#x}: unknown command"
        );
        assert!(
            changed.count_ones() + u32::from(srtp) <= 1,
            "GCMD {value:#x}: two commands"
        );
        if srtp {
            self.gsts.set(status & !SRTP);
            if !self.stuck.get() {
                self.rta.set(self.rtaddr.get());
                self.gsts.set(status | SRTP);
            }
        } else if !self.stuck.get() {
            self.gsts.set(status ^ changed);
        }
    }
}
