// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::cell::Cell;

use super::*;
use crate::descriptor::{iotlb_global, wait};
use sim::{Pages, QEMU_HAW, Sim, Word};

#[test]
fn submits_to_the_invalidation_queue() {
    let sim = Sim::default();
    let mut regs = Regs::new(&sim, QEMU_HAW);
    let (mut queue, frame) = Pages::one();
    let word = Word::alloc();
    let status = word.status();
    regs.set_iqa(frame);
    regs.set_qie();
    assert_eq!(sim.iqa.get(), frame);
    assert_eq!(regs.status() & QIE, QIE);
    assert_eq!(*sim.commands.borrow(), [QIE]);
    let descs = [iotlb_global(), wait(status.addr(), 7)];
    for (slot, d) in descs.iter().enumerate() {
        queue.write(frame, 2 * slot as u64, d.lo);
        queue.write(frame, 2 * slot as u64 + 1, d.hi);
    }
    // SAFETY: only this unit's waits name the word.
    assert_eq!(unsafe { regs.wait_status(&status) }, 0);
    regs.submit(&queue, 2);
    // SAFETY: as above.
    assert_eq!(unsafe { regs.wait_status(&status) }, 7);
    assert_eq!(*sim.completed.borrow(), descs);
    assert_eq!((sim.head.get(), sim.tail.get()), (2, 2));
}

#[test]
fn turns_off_what_firmware_left_on() {
    let sim = Sim {
        gsts: Cell::new(QIE | IRE),
        head: Cell::new(5),
        tail: Cell::new(5),
        ..Sim::default()
    };
    let mut regs = Regs::new(&sim, QEMU_HAW);
    regs.mask_fault_events();
    assert_eq!(sim.fectl.get(), IM);
    regs.clear_ire();
    assert_eq!(regs.status() & IRE, 0);
    assert_eq!(regs.queue_ends(), (5 << 4, 5 << 4));
    regs.clear_qie();
    assert_eq!(regs.status() & QIE, 0);
    assert_eq!(*sim.commands.borrow(), [QIE, 0]);
    assert_eq!(sim.head.get(), 0);
}

#[test]
fn keeps_a_queue_with_descriptors_to_fetch() {
    let sim = Sim {
        gsts: Cell::new(QIE),
        head: Cell::new(3),
        tail: Cell::new(5),
        ..Sim::default()
    };
    let mut regs = Regs::new(&sim, QEMU_HAW);
    assert_eq!(regs.queue_ends(), (3 << 4, 5 << 4));
    regs.clear_qie();
    assert_eq!(regs.status() & QIE, QIE);
}
