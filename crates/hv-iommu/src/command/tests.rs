// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::cell::Cell;

use super::*;
use crate::regs::sim::{QEMU_HAW, Sim};

#[test]
fn enables_translation_with_hvs_root_table() {
    let sim = Sim::default();
    let mut regs = Regs::new(&sim, QEMU_HAW);
    assert_eq!(set_root_table(&mut regs, 0x7000), Ok(()));
    assert_eq!(enable_translation(&mut regs), Ok(()));
    assert_eq!(sim.rta.get(), 0x7000);
    assert_eq!(sim.gsts.get(), TE | SRTP);
    assert_eq!(*sim.commands.borrow(), [SRTP, TE]);
}

#[test]
fn takes_over_translation_that_firmware_enabled() {
    let sim = Sim {
        gsts: Cell::new(TE | SRTP),
        rta: Cell::new(0x5000),
        ..Sim::default()
    };
    let mut regs = Regs::new(&sim, QEMU_HAW);
    assert_eq!(set_root_table(&mut regs, 0x7000), Ok(()));
    assert_eq!(enable_translation(&mut regs), Ok(()));
    assert_eq!(sim.rta.get(), 0x7000);
    // Translation stays on throughout: hv's one command repeats TE.
    assert_eq!(*sim.commands.borrow(), [TE | SRTP]);
}

#[test]
fn gives_up_on_a_stuck_unit() {
    let stuck = || Sim {
        stuck: Cell::new(true),
        ..Sim::default()
    };
    let sim = stuck();
    assert_eq!(
        set_root_table(&mut Regs::new(&sim, QEMU_HAW), 0x7000),
        Err(Timeout)
    );
    assert_eq!(sim.rta.get(), 0);
    let sim = stuck();
    assert_eq!(
        enable_translation(&mut Regs::new(&sim, QEMU_HAW)),
        Err(Timeout)
    );
    assert_eq!(sim.gsts.get(), 0);
}
