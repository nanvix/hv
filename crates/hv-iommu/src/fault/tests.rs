// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::regs::sim::{QEMU_CAP, QEMU_ECAP, QEMU_HAW, QEMU_HAW_FIELD, QEMU_VER, Sim};

fn records() -> Records {
    let caps = Caps::new(QEMU_HAW_FIELD, QEMU_VER, QEMU_CAP, QEMU_ECAP);
    Records::new(&caps).expect("QEMU's fault record lies in the first page")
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
