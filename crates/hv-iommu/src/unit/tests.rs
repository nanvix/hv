// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::cell::Cell;

use super::*;
use crate::descriptor::{context_global, iotlb_global, wait};
use crate::regs::sim::{IP, Pages, QEMU_CAP, QEMU_ECAP, QEMU_HAW_FIELD, QEMU_VER, Sim, Word};
use crate::regs::{EPM, IM, PFO, PRS, SRTP, TE};

/// Takes over the simulated unit `sim`, with a queue whose waits write `word` and hv's root
/// table at 0x7000.
fn start<'a>(sim: &'a Sim, word: &Word) -> Result<Unit<&'a Sim, Pages>, Error> {
    let (pages, frame) = Pages::one();
    // SAFETY: each test gives a fresh `word` to one unit and builds no waits of its own. The
    // simulated unit reads the pages themselves, only while the test submits, so dropping them
    // frees nothing it may fetch, and it walks no translation tables, so 0x7000 needs none.
    unsafe { Unit::start(sim, QEMU_HAW_FIELD, pages, frame, word.status(), 0x7000) }
}

#[test]
fn starts_a_unit_that_firmware_left_off() {
    let sim = Sim::default();
    let word = Word::alloc();
    let unit = start(&sim, &word).unwrap();
    assert_eq!(unit.caps().haw, 48);
    assert_eq!(sim.fectl.get(), IM);
    assert_eq!(sim.rta.get(), 0x7000);
    assert_eq!(sim.gsts.get(), TE | SRTP | QIE);
    assert_eq!(*sim.commands.borrow(), [QIE, QIE | SRTP, QIE | TE]);
    assert_eq!(
        *sim.completed.borrow(),
        [context_global(), iotlb_global(), wait(word.addr(), 1)]
    );
}

#[test]
fn takes_over_a_unit_that_firmware_left_on() {
    // Firmware's last request ended with a wait, which the unit fetched, a fault event is pending,
    // and a reserved bit of FECTL_REG reads as 1.
    let sim = Sim {
        gsts: Cell::new(TE | SRTP | QIE | IRE),
        rta: Cell::new(0x5000),
        head: Cell::new(9),
        tail: Cell::new(9),
        last_wait: Cell::new(true),
        fectl: Cell::new(IP | 1 << 3),
        ..Sim::default()
    };
    let word = Word::alloc();
    start(&sim, &word).unwrap();
    assert_eq!(sim.rta.get(), 0x7000);
    assert_eq!(sim.gsts.get(), TE | SRTP | QIE);
    // Masking fault events leaves the pending one as it is, since software can't clear IP, and the
    // reserved bit.
    assert_eq!(sim.fectl.get(), IM | IP | 1 << 3);
    // Interrupt remapping and firmware's queue go off, and translation stays on throughout.
    assert_eq!(
        *sim.commands.borrow(),
        [TE | QIE, TE, TE | QIE, TE | QIE | SRTP]
    );
}

#[test]
fn waits_for_firmwares_queue() {
    let sim = Sim {
        gsts: Cell::new(QIE),
        iqa: Cell::new(0x5000),
        head: Cell::new(3),
        tail: Cell::new(5),
        ..Sim::default()
    };
    let word = Word::alloc();
    let queue = Error::FirmwareQueue {
        iqa: 0x5000,
        head: 3 << 4,
        tail: 5 << 4,
    };
    assert_eq!(start(&sim, &word).err(), Some(queue));
    assert!(sim.commands.borrow().is_empty());
}

#[test]
fn stops_when_firmwares_queue_stays_on() {
    // Firmware's last descriptor wasn't a wait, so the unit keeps its queue on.
    let sim = Sim {
        gsts: Cell::new(QIE),
        iqa: Cell::new(0x5000),
        head: Cell::new(9),
        tail: Cell::new(9),
        ..Sim::default()
    };
    let word = Word::alloc();
    let queue = Error::FirmwareQueue {
        iqa: 0x5000,
        head: 9 << 4,
        tail: 9 << 4,
    };
    assert_eq!(start(&sim, &word).err(), Some(queue));
    assert_eq!(*sim.commands.borrow(), [0]);
    assert_eq!(sim.gsts.get(), QIE);
}

#[test]
fn drops_faults_recorded_before_the_takeover() {
    let sim = Sim::default();
    sim.record_fault(0x1000, 5 << 32);
    sim.record_fault(0x2000, 5 << 32 | 0x18);
    let word = Word::alloc();
    let mut unit = start(&sim, &word).unwrap();
    assert_eq!(sim.fsts.get(), 0);
    assert_eq!(unit.take_fault(), None);
    assert!(!unit.take_overflow());
    // A blocked DMA read from 00:02.0 of 0xd000, recorded once hv runs the unit.
    sim.record_fault(0xd000, 1 << 62 | 5 << 32 | 0x10);
    let fault = Fault {
        source_id: 0x10,
        page: 0xd000,
        read: true,
        reason: 5,
    };
    assert_eq!(unit.take_fault(), Some(fault));
}

#[test]
fn drops_the_faults_in_every_record_before_the_takeover() {
    // A unit with four fault-recording registers (CAP_REG.NFR = 3), which recorded four faults and
    // dropped a fifth.
    let sim = Sim {
        extra_cap: Cell::new(3 << 40),
        ..Sim::default()
    };
    for source_id in [0x10, 0x18, 0x20, 0x28, 0x30] {
        sim.record_fault(0x1000, 5 << 32 | source_id);
    }
    assert_eq!(sim.fsts.get(), PFO | fault::PPF);
    let word = Word::alloc();
    let mut unit = start(&sim, &word).unwrap();
    assert_eq!(sim.fsts.get(), 0);
    assert!(sim.frcd.iter().all(|record| record.get().1 >> 63 == 0));
    assert_eq!(unit.take_fault(), None);
}

#[test]
fn turns_protected_memory_off_once_translating() {
    // A unit with a protected low-memory region (CAP_REG.PLMR) that firmware enabled, and a
    // reserved bit of PMEN_REG that reads as 1, which stays.
    let sim = Sim {
        pmen: Cell::new(EPM | PRS | 1 << 4),
        extra_cap: Cell::new(1 << 5),
        ..Sim::default()
    };
    let word = Word::alloc();
    assert!(start(&sim, &word).unwrap().caps().plmr);
    assert_eq!(sim.pmen.get(), 1 << 4);
    assert_eq!(sim.gsts.get() & TE, TE);
}

#[test]
fn waits_until_protected_memory_is_off() {
    // The regions stay enabled for 5 reads of PMEN_REG after EPM clears.
    let sim = Sim {
        pmen: Cell::new(EPM | PRS),
        extra_cap: Cell::new(1 << 5),
        prs_reads: Cell::new(5),
        ..Sim::default()
    };
    let word = Word::alloc();
    start(&sim, &word).unwrap();
    assert_eq!(sim.prs_reads.get(), 0);
    assert_eq!(sim.pmen.get(), 0);
}

#[test]
fn waits_for_a_change_of_protected_memory_that_firmware_left_pending() {
    // Firmware turned the regions on, and handed the unit over before PRS showed it.
    let sim = Sim {
        pmen: Cell::new(EPM),
        extra_cap: Cell::new(1 << 5),
        prs_reads: Cell::new(3),
        ..Sim::default()
    };
    let word = Word::alloc();
    start(&sim, &word).unwrap();
    assert_eq!(sim.prs_reads.get(), 0);
    assert_eq!(sim.pmen.get(), 0);
}

#[test]
fn stops_before_its_first_command_when_a_pending_change_never_completes() {
    let sim = Sim {
        pmen: Cell::new(EPM),
        extra_cap: Cell::new(1 << 5),
        prs_reads: Cell::new(u32::MAX),
        ..Sim::default()
    };
    let word = Word::alloc();
    assert!(matches!(start(&sim, &word), Err(Error::Timeout)));
    // The unit is as firmware left it.
    assert!(sim.commands.borrow().is_empty());
    assert_eq!((sim.pmen.get(), sim.fectl.get()), (EPM, 0));
}

#[test]
fn stops_when_protected_memory_stays_on() {
    let sim = Sim {
        pmen: Cell::new(EPM | PRS),
        extra_cap: Cell::new(1 << 5),
        prs_reads: Cell::new(u32::MAX),
        ..Sim::default()
    };
    let word = Word::alloc();
    assert!(matches!(start(&sim, &word), Err(Error::Timeout)));
    // EPM is clear, the regions are still enabled, and translation stays on.
    assert_eq!(sim.pmen.get(), PRS);
    assert_eq!(sim.gsts.get() & TE, TE);
}

#[test]
fn refuses_what_lies_beyond_the_host_address_width() {
    let sim = Sim::default();
    let word = Word::alloc();
    let start_with = |haw_field, rta| {
        let (pages, frame) = Pages::one();
        // SAFETY: the test builds no waits of its own, and every call is refused before the unit
        // gets a queue or a root table, so no wait ever names `word`, and no table needs to exist.
        unsafe { Unit::start(&sim, haw_field, pages, frame, word.status(), rta) }.err()
    };
    assert_eq!(
        start_with(QEMU_HAW_FIELD, 1 << 48),
        Some(Error::AddressWidth)
    );
    assert_eq!(start_with(52, 0x7000), Some(Error::AddressWidth));
    // The queue and the status word, in host memory, lie above 2^12.
    assert_eq!(start_with(11, 0), Some(Error::AddressWidth));
    // Only the queue frame, then only the status word, at 2^48: host memory lies below it.
    let (pages, frame) = Pages::one();
    assert!(frame >> 48 == 0 && word.addr() >> 48 == 0);
    // SAFETY: as for `start_with`.
    let queue = unsafe { Unit::start(&sim, QEMU_HAW_FIELD, pages, 1 << 48, word.status(), 0x7000) };
    assert_eq!(queue.err(), Some(Error::AddressWidth));
    let (pages, frame) = Pages::one();
    // SAFETY: as for `start_with`. The word is host memory, which `Status::new` zeroes through its
    // host address; the unit would get 2^48 as its physical address.
    let status = unsafe { Status::new(word.addr() as usize, 1 << 48) };
    // SAFETY: as for `start_with`.
    let far = unsafe { Unit::start(&sim, QEMU_HAW_FIELD, pages, frame, status, 0x7000) };
    assert_eq!(far.err(), Some(Error::AddressWidth));
    assert!(sim.commands.borrow().is_empty());
    assert_eq!(sim.fectl.get(), 0);
}

#[test]
fn checks_capabilities_in_starts_order() {
    let caps = |cap| Caps::new(QEMU_HAW_FIELD, QEMU_VER, cap, QEMU_ECAP);
    assert!(check(&caps(QEMU_CAP)).is_ok());
    // Caching mode (CAP_REG.CM).
    let caching = Some(Error::Unsupported(Unsupported::CachingMode));
    assert_eq!(check(&caps(QEMU_CAP | 1 << 7)).err(), caching);
    // Fault-recording registers from byte 0x3ff0 (CAP_REG.FRO), beyond the page that hv maps.
    let far = QEMU_CAP | 0x3ff << 24;
    assert_eq!(check(&caps(far)).err(), Some(Error::FaultRecords));
    assert_eq!(check(&caps(far | 1 << 7)).err(), caching);
}

#[test]
fn refuses_requests_after_a_timeout() {
    let sim = Sim::default();
    let word = Word::alloc();
    let mut unit = start(&sim, &word).unwrap();
    sim.stuck.set(true);
    assert_eq!(unit.invalidate(&[iotlb_global()]), Err(Timeout));
    sim.stuck.set(false);
    let tail = sim.tail.get();
    // The first request may still be pending, so the queue takes no more.
    assert_eq!(unit.invalidate(&[iotlb_global()]), Err(Timeout));
    assert_eq!(sim.tail.get(), tail);
    assert_eq!(sim.completed.borrow().len(), 3);
}

#[test]
fn refuses_what_isnt_an_invalidation() {
    let sim = Sim::default();
    let word = Word::alloc();
    let mut unit = start(&sim, &word).unwrap();
    let tail = sim.tail.get();
    assert_eq!(unit.invalidate(&[wait(word.addr(), 9)]), Err(Timeout));
    let many = [iotlb_global(); SLOTS as usize - 1];
    assert_eq!(unit.invalidate(&many), Err(Timeout));
    assert_eq!(sim.tail.get(), tail);
    assert_eq!(unit.invalidate(&[iotlb_global()]), Ok(()));
}
