// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A simulated remapping unit for host tests, with the capabilities of QEMU's intel-iommu
//! (docs/nested-probe.md). It completes each command at once, unless it's stuck.

use std::cell::{Cell, RefCell};
use std::vec::Vec;

use super::*;

/// The DMAR's Host Address Width, VER_REG, CAP_REG, and ECAP_REG of QEMU's intel-iommu.
pub const QEMU_HAW_FIELD: u8 = 47;

pub const QEMU_VER: u32 = 0x10;

pub const QEMU_CAP: u64 = 0x80d2_008c_222f_0606;

pub const QEMU_ECAP: u64 = 0xf42;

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
}

impl sealed::Sealed for &Sim {}

impl Bus for &Sim {
    fn read32(&self, offset: usize) -> u32 {
        match offset {
            VER => QEMU_VER,
            GSTS => self.gsts.get(),
            _ => panic!("32-bit read of {offset:#x}"),
        }
    }

    fn read64(&self, offset: usize) -> u64 {
        match offset {
            CAP => QEMU_CAP,
            ECAP => QEMU_ECAP,
            _ => panic!("64-bit read of {offset:#x}"),
        }
    }

    fn write32(&self, offset: usize, value: u32) {
        assert_eq!(offset, GCMD, "32-bit write of {offset:#x}");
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

    fn write64(&self, offset: usize, value: u64) {
        assert_eq!(offset, RTADDR, "64-bit write of {offset:#x}");
        self.rtaddr.set(value);
    }
}
