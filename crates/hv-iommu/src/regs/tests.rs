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
    // SAFETY: only waits submitted through these registers name the word, and nothing else
    // writes it.
    assert_eq!(unsafe { regs.wait_status(&status) }, 0);
    // SAFETY: the test turned queued invalidation on with these registers and this queue, the
    // simulated unit reads the pages themselves, and the test changes no slot. The wait writes
    // `status`'s word, which `Word` keeps for these registers' waits alone.
    unsafe { regs.submit(&queue, 2) };
    // SAFETY: as for the first read.
    assert_eq!(unsafe { regs.wait_status(&status) }, 7);
    assert_eq!(*sim.completed.borrow(), descs);
    assert_eq!((sim.head.get(), sim.tail.get()), (2, 2));
}

#[test]
fn turns_off_what_firmware_left_on() {
    // Firmware's last request ended with a wait, which the unit fetched.
    let sim = Sim {
        gsts: Cell::new(QIE | IRE),
        head: Cell::new(5),
        tail: Cell::new(5),
        last_wait: Cell::new(true),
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
        last_wait: Cell::new(true),
        ..Sim::default()
    };
    let mut regs = Regs::new(&sim, QEMU_HAW);
    assert_eq!(regs.queue_ends(), (3 << 4, 5 << 4));
    regs.clear_qie();
    assert_eq!(regs.status() & QIE, QIE);
}

#[test]
fn keeps_a_queue_whose_last_descriptor_isnt_a_wait() {
    let sim = Sim {
        gsts: Cell::new(QIE),
        head: Cell::new(5),
        tail: Cell::new(5),
        ..Sim::default()
    };
    let mut regs = Regs::new(&sim, QEMU_HAW);
    assert_eq!(regs.queue_ends(), (5 << 4, 5 << 4));
    regs.clear_qie();
    assert_eq!(regs.status() & QIE, QIE);
}

#[test]
fn reaches_the_registers_in_the_window() {
    let mut page = [0u64; WINDOW as usize / 8];
    page[1] = 0x1122_3344_5566_7788;
    // SAFETY: `page` stands for a unit's first 4 KiB, and only `mmio` accesses it.
    let mmio = unsafe { Mmio::new(page.as_mut_ptr() as usize) };
    assert_eq!(mmio.read64(CAP), 0x1122_3344_5566_7788);
    mmio.write32(WINDOW as usize - 4, 7);
    assert_eq!(mmio.read32(WINDOW as usize - 4), 7);
}

#[test]
#[should_panic(expected = "no 4-byte VT-d register at 0x1")]
fn refuses_unaligned_registers() {
    let mut page = [0u64; WINDOW as usize / 8];
    // SAFETY: as above.
    let mmio = unsafe { Mmio::new(page.as_mut_ptr() as usize) };
    mmio.read32(1);
}

#[test]
#[should_panic(expected = "no 8-byte VT-d register at 0x1000")]
fn refuses_registers_outside_the_window() {
    let mut page = [0u64; WINDOW as usize / 8];
    // SAFETY: as above.
    let mmio = unsafe { Mmio::new(page.as_mut_ptr() as usize) };
    mmio.write64(WINDOW as usize, 0);
}
