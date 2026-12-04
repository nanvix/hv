// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::descriptor::{iotlb_domain, wait};
use crate::mem::VtdMem;
use crate::regs::sim::{HostFrames, QEMU_HAW_FIELD, Sim, Word, host_clflush};

/// Memory for tables in host pages, which it reaches at their addresses, and which flushes its
/// writes if the host has `clflush`.
fn host_mem() -> VtdMem {
    // SAFETY: the tests' frames are host pages that only their tables and queues use, and the
    // memory flushes only where CPUID reports `clflush`.
    unsafe { VtdMem::new(0, host_clflush()) }
}

#[test]
fn drains_every_unit_after_a_hide() {
    let sims = [Sim::default(), Sim::default()];
    let words = [Word::alloc(), Word::alloc()];
    let mut queues = HostFrames::new(2);
    let mut frames = HostFrames::new(2);
    let mut domain = Domain::new(host_mem(), HostFrames::new(16), 3, 1 << 48).unwrap();
    assert_eq!(domain.map(0, 0x8_0000), Ok(()));
    let tables = Tables::new(host_mem(), &mut frames, domain.root(), u64::MAX).unwrap();
    let mut iommu = Iommu::new(tables, domain, Ghost::assume_new());
    for (sim, word) in sims.iter().zip(&words) {
        let frame = queues.alloc().unwrap();
        let mut queue = host_mem();
        queue.adopt(frame);
        let root = iommu.root();
        // SAFETY: each unit gets a fresh word of its own, the test builds no waits of its own,
        // and its memories, `VtdMem`s, flush every write and free nothing when dropped. The
        // simulated units walk no translation tables.
        let unit = unsafe { Unit::start(sim, QEMU_HAW_FIELD, queue, frame, word.status(), root) };
        iommu.add(unit.unwrap());
        assert_eq!(sim.rta.get(), root);
    }
    assert_eq!(iommu.count(), 2);
    assert_eq!(iommu.hide(0x4_1234), Ok(()));
    assert_eq!(iommu.drain(), Ok(()));
    for (sim, word) in sims.iter().zip(&words) {
        assert_eq!(
            sim.completed.borrow()[3..],
            [iotlb_domain(ROOT_DID), wait(word.addr(), 2)]
        );
    }
    iommu.reveal(0x4_1234);
    assert_eq!(iommu.take_fault(1), None);
}

#[test]
fn reports_each_units_faults_in_turn() {
    let sims = [Sim::default(), Sim::default()];
    let words = [Word::alloc(), Word::alloc()];
    let mut queues = HostFrames::new(2);
    let mut frames = HostFrames::new(2);
    let domain = Domain::new(host_mem(), HostFrames::new(1), 3, 1 << 48).unwrap();
    let tables = Tables::new(host_mem(), &mut frames, domain.root(), u64::MAX).unwrap();
    let mut iommu = Iommu::new(tables, domain, Ghost::assume_new());
    for (sim, word) in sims.iter().zip(&words) {
        let frame = queues.alloc().unwrap();
        let mut queue = host_mem();
        queue.adopt(frame);
        let root = iommu.root();
        // SAFETY: each unit gets a fresh word of its own, the test builds no waits of its own,
        // and its memories, `VtdMem`s, flush every write and free nothing when dropped. The
        // simulated units walk no translation tables.
        let unit = unsafe { Unit::start(sim, QEMU_HAW_FIELD, queue, frame, word.status(), root) };
        iommu.add(unit.unwrap());
    }
    assert_eq!(iommu.next_fault(), None);
    // Unit 0's one record holds a read from 00:03.0, so it drops the next fault, from 00:02.0;
    // unit 1 records a write.
    sims[0].record_fault(0x1000, 1 << 62 | 6 << 32 | 0x18);
    sims[0].record_fault(0x2000, 6 << 32 | 0x10);
    sims[1].record_fault(0x3000, 5 << 32 | 0x10);
    let read = Fault {
        source_id: 0x18,
        page: 0x1000,
        read: true,
        reason: 6,
    };
    let write = Fault {
        source_id: 0x10,
        page: 0x3000,
        read: false,
        reason: 5,
    };
    assert_eq!(
        iommu.next_fault(),
        Some(DmaFault::Recorded {
            unit: 0,
            fault: read
        })
    );
    assert_eq!(iommu.next_fault(), Some(DmaFault::Lost { unit: 0 }));
    assert_eq!(
        iommu.next_fault(),
        Some(DmaFault::Recorded {
            unit: 1,
            fault: write
        })
    );
    assert_eq!(iommu.next_fault(), None);
    assert_eq!(sims[0].fsts.get(), 0);
}

#[test]
fn reports_a_unit_that_doesnt_drain() {
    let sim = Sim::default();
    let word = Word::alloc();
    let mut queues = HostFrames::new(1);
    let mut frames = HostFrames::new(2);
    let domain = Domain::new(host_mem(), HostFrames::new(1), 3, 1 << 48).unwrap();
    let tables = Tables::new(host_mem(), &mut frames, domain.root(), u64::MAX).unwrap();
    let mut iommu = Iommu::new(tables, domain, Ghost::assume_new());
    let frame = queues.alloc().unwrap();
    let mut queue = host_mem();
    queue.adopt(frame);
    let root = iommu.root();
    // SAFETY: the unit gets a fresh word, the test builds no waits of its own, and its memories,
    // `VtdMem`s, flush every write and free nothing when dropped. The simulated unit walks no
    // translation tables.
    let unit = unsafe { Unit::start(&sim, QEMU_HAW_FIELD, queue, frame, word.status(), root) };
    iommu.add(unit.unwrap());
    sim.stuck.set(true);
    assert_eq!(iommu.drain(), Err(Timeout));
}
