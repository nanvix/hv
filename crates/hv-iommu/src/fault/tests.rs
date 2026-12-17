// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::cell::Cell;

use super::*;
use crate::regs::sim::{QEMU_CAP, QEMU_ECAP, QEMU_HAW, QEMU_HAW_FIELD, QEMU_VER, Sim};

fn records() -> Records {
    let caps = Caps::new(QEMU_HAW_FIELD, QEMU_VER, QEMU_CAP, QEMU_ECAP);
    Records::new(&caps).expect("QEMU's fault record lies in the first page")
}

/// A unit like QEMU's, but with `n` fault-recording registers (CAP_REG.NFR = n - 1), which fills
/// record `next` next, and its records.
fn with_records(n: u64, next: usize) -> (Sim, Records) {
    let nfr = (n - 1) << 40;
    let sim = Sim {
        extra_cap: Cell::new(nfr),
        next_frcd: Cell::new(next),
        ..Sim::default()
    };
    let caps = Caps::new(QEMU_HAW_FIELD, QEMU_VER, QEMU_CAP | nfr, QEMU_ECAP);
    let records = Records::new(&caps).expect("the fault records lie in the first page");
    (sim, records)
}

#[test]
fn takes_and_clears_a_recorded_fault() {
    let sim = Sim::default();
    let mut regs = Regs::new(&sim, QEMU_HAW);
    assert_eq!(take_fault(&mut regs, &records()), None);
    // A blocked DMA write from 00:02.0 to 0x1234_5678, as the nested-VMX probe saw: reason 5.
    sim.record_fault(0x1234_5000, 0x5_0000_0010);
    let fault = Fault {
        source_id: 0x10,
        page: 0x1234_5000,
        read: false,
        reason: 5,
    };
    assert_eq!(take_fault(&mut regs, &records()), Some(fault));
    assert_eq!(sim.fsts.get() & PPF, 0);
    assert_eq!(take_fault(&mut regs, &records()), None);
}

#[test]
fn reports_dropped_faults_once() {
    let sim = Sim::default();
    let mut regs = Regs::new(&sim, QEMU_HAW);
    sim.record_fault(0x1000, 1 << 62 | 1 << 32 | 0x10);
    sim.record_fault(0x2000, 1 << 32 | 0x18);
    assert!(take_overflow(&mut regs));
    assert!(!take_overflow(&mut regs));
    let fault = take_fault(&mut regs, &records()).unwrap();
    assert!(fault.read && fault.page == 0x1000 && fault.source_id == 0x10);
}

#[test]
fn records_again_once_the_overflow_is_taken() {
    let sim = Sim::default();
    let mut regs = Regs::new(&sim, QEMU_HAW);
    sim.record_fault(0x1000, 1 << 32 | 0x10);
    // QEMU folds a second fault from the same requester into the pending one.
    sim.record_fault(0x2000, 1 << 32 | 0x10);
    assert!(!take_overflow(&mut regs));
    sim.record_fault(0x3000, 1 << 32 | 0x18);
    assert_eq!(
        take_fault(&mut regs, &records()).map(|f| f.page),
        Some(0x1000)
    );
    // The unit drops faults until hv takes the overflow.
    sim.record_fault(0x4000, 1 << 32 | 0x18);
    assert_eq!(take_fault(&mut regs, &records()), None);
    assert!(take_overflow(&mut regs));
    sim.record_fault(0x5000, 1 << 32 | 0x18);
    assert_eq!(
        take_fault(&mut regs, &records()).map(|f| f.page),
        Some(0x5000)
    );
}

#[test]
fn needs_its_records_in_the_mapped_page() {
    let beyond = (0x100u64 << 24) | (QEMU_CAP & !(0x3ff << 24));
    let caps = Caps::new(QEMU_HAW_FIELD, QEMU_VER, beyond, QEMU_ECAP);
    assert!(Records::new(&caps).is_none());
}

#[test]
fn takes_each_fault_in_turn_from_the_record_that_the_status_names() {
    // Of four records, the unit fills record 2 first, and then the others in turn, around: faults
    // from 00:02.0, 00:03.0, 00:04.0, and 00:05.0 go to records 2, 3, 0, and 1.
    let (sim, records) = with_records(4, 2);
    let mut regs = Regs::new(&sim, QEMU_HAW);
    let faults = [0x10, 0x18, 0x20, 0x28].map(|source_id| Fault {
        source_id,
        page: u64::from(source_id) << 12,
        read: false,
        reason: 5,
    });
    for fault in faults {
        sim.record_fault(fault.page, 5 << 32 | u64::from(fault.source_id));
    }
    assert_eq!(sim.fsts.get(), 2 << 8 | PPF);
    // FSTS_REG.FRI names record 2 while any record holds a fault, and each poll starts there: it
    // takes record 2's fault (record 0 holds a newer one), then record 3's past the cleared
    // record 2, then records 0's and 1's, around.
    for fault in faults {
        assert_eq!(take_fault(&mut regs, &records), Some(fault));
    }
    assert_eq!(take_fault(&mut regs, &records), None);
    assert_eq!(sim.fsts.get() & PPF, 0);
}

#[test]
fn clears_only_the_record_that_it_takes() {
    // Of three records, the unit fills record 1 and then record 2.
    let (sim, records) = with_records(3, 1);
    let mut regs = Regs::new(&sim, QEMU_HAW);
    sim.record_fault(0x1000, 1 << 62 | 6 << 32 | 0x10);
    sim.record_fault(0x2000, 5 << 32 | 0x18);
    let second = sim.frcd[2].get();
    assert_eq!(
        take_fault(&mut regs, &records).map(|f| f.page),
        Some(0x1000)
    );
    // Record 1 is free again, and record 2 still holds its fault, which keeps PPF set.
    assert_eq!(sim.frcd[1].get().1 >> 63, 0);
    assert_eq!(sim.frcd[2].get(), second);
    assert_eq!(sim.fsts.get(), 1 << 8 | PPF);
    // The next poll takes that fault, and the one after finds none.
    let fault = Fault {
        source_id: 0x18,
        page: 0x2000,
        read: false,
        reason: 5,
    };
    assert_eq!(take_fault(&mut regs, &records), Some(fault));
    assert_eq!(take_fault(&mut regs, &records), None);
    assert_eq!(sim.fsts.get() & PPF, 0);
}

#[test]
fn takes_a_newer_fault_first_once_the_unit_comes_back_around() {
    // Of two records, the unit fills record 0 and then record 1, and hv takes record 0's fault.
    let (sim, records) = with_records(2, 0);
    let mut regs = Regs::new(&sim, QEMU_HAW);
    sim.record_fault(0x1000, 5 << 32 | 0x10);
    sim.record_fault(0x2000, 5 << 32 | 0x18);
    let page = |regs: &mut Regs<&Sim>| take_fault(regs, &records).map(|f| f.page);
    assert_eq!(page(&mut regs), Some(0x1000));
    // The unit's next fault goes to record 0 again, around, while record 1's fault keeps PPF set
    // and FRI on record 0: the scan takes the newer fault first, then the older one, then none.
    sim.record_fault(0x3000, 5 << 32 | 0x20);
    assert_eq!(sim.fsts.get(), PPF);
    assert_eq!(page(&mut regs), Some(0x3000));
    assert_eq!(page(&mut regs), Some(0x2000));
    assert_eq!(page(&mut regs), None);
}
