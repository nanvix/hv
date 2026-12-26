// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::amdvi::regs::{self, CONTROL, EVT_HEAD, EVT_TAIL, STATUS};
use crate::amdvi::sim::Sim;
use crate::amdvi::unit::SLOTS_LOG;
use crate::regs::sim::Pages;

/// The IOMMU that `sim` simulates, turned on with its event log in a page of its own, and hv's
/// view of that log. The page must outlive the log.
fn on(sim: &Sim) -> (Regs<&Sim>, Log, Pages) {
    let (pages, frame) = Pages::one();
    let mut regs = Regs::new(sim, false);
    regs.set_evt_log(regs::log_base(frame, SLOTS_LOG));
    regs.turn_on();
    // SAFETY: the page is host memory that the test owns, and only the simulated IOMMU writes it.
    let log = unsafe { Log::new(frame as usize, frame) };
    (regs, log, pages)
}

/// An IO_PAGE_FAULT at a page that isn't present, by DeviceID `device`, as hardware logs it.
fn not_present(device: u64) -> u64 {
    2 << 60 | device
}

/// What `not_present(device)` at `addr` reports.
fn fault(device: u16, addr: u64) -> Option<Report> {
    Some(Report::Logged(Event::PageFault {
        device,
        addr,
        access: Access::Memory(None),
        present: false,
        permission: false,
        reserved: false,
    }))
}

#[test]
fn decodes_the_events_that_a_devices_request_causes() {
    // A write by 00:03.0 to a present page that it may not write (PR, PE, and RW set).
    let lo = 2 << 60 | 1 << 54 | 1 << 53 | 1 << 52 | 0x18;
    let write = Event::PageFault {
        device: 0x18,
        addr: 0x1234_5678,
        access: Access::Memory(Some(true)),
        present: true,
        permission: true,
        reserved: false,
    };
    assert_eq!(decode(lo, 0x1234_5678), write);
    // RW means nothing for a page that isn't present.
    let absent = Event::PageFault {
        device: 0x18,
        addr: 0x7e000,
        access: Access::Memory(None),
        present: false,
        permission: false,
        reserved: false,
    };
    assert_eq!(decode(lo & !(0x5 << 52), 0x7e000), absent);
    // QEMU's IOMMU sets I in its IO page faults, and puts the access in bits 48 and 49.
    let qemu = Event::PageFault {
        device: 0x18,
        addr: 0x7e000,
        access: Access::Interrupt,
        present: false,
        permission: false,
        reserved: false,
    };
    assert_eq!(decode(0x2009_0000_0000_0018, 0x7e000), qemu);
    let illegal = Event::IllegalDte {
        device: 0xa0f3,
        addr: 0xfee0_0000,
        access: Access::Memory(Some(false)),
        reserved: true,
    };
    assert_eq!(decode(1 << 60 | 1 << 55 | 0xa0f3, 0xfee0_0000), illegal);
    // A target abort (Type 10b) of a translation request's device table read.
    let dev_tab = Event::DevTabError {
        device: 0x10,
        addr: 0x40_0200,
        access: Access::Translation,
        kind: 2,
    };
    assert_eq!(
        decode(3 << 60 | 2 << 57 | 1 << 56 | 0x10, 0x40_0200),
        dev_tab
    );
    // A data error (Type 11b) of a write's page table walk.
    let page_tab = Event::PageTabError {
        device: 0x18,
        addr: 0x5_0008,
        access: Access::Memory(Some(true)),
        kind: 3,
    };
    assert_eq!(
        decode(4 << 60 | 3 << 57 | 1 << 53 | 0x18, 0x5_0008),
        page_tab
    );
    // A read in the interrupt range (Type 000b), and a translation request in a special range
    // (Type 001b with TR).
    let read = Event::InvalidRequest {
        device: 0x18,
        addr: 0xfdf8_0000,
        translation: false,
        kind: 0,
    };
    assert_eq!(decode(8 << 60 | 0x18, 0xfdf8_0000), read);
    let translation = Event::InvalidRequest {
        device: 0x18,
        addr: 0xfdfc_0000,
        translation: true,
        kind: 1,
    };
    assert_eq!(
        decode(8 << 60 | 1 << 57 | 1 << 56 | 0x18, 0xfdfc_0000),
        translation
    );
}

#[test]
fn takes_any_other_entry_as_it_is() {
    // ILLEGAL_COMMAND_ERROR, and an enhanced INVALID_DEVICE_REQUEST (Type's bit 3, bit 55).
    let (lo, hi) = (5 << 60, 0x61_0010);
    assert_eq!(decode(lo, hi), Event::Other { code: 5, lo, hi });
    let lo = 8 << 60 | 1 << 55 | 0x18;
    assert_eq!(decode(lo, 0), Event::Other { code: 8, lo, hi: 0 });
}

#[test]
fn takes_each_logged_event_once_and_moves_the_head_past_it() {
    let sim = Sim::default();
    let (mut regs, mut log, _pages) = on(&sim);
    assert_eq!(take(&mut regs, &mut log), None);
    sim.log_event(not_present(0x18), 0x1000);
    sim.log_event(not_present(0x20), 0x2000);
    assert_eq!(take(&mut regs, &mut log), fault(0x18, 0x1000));
    assert_eq!(sim.reg(EVT_HEAD), 1 << 4);
    assert_eq!(take(&mut regs, &mut log), fault(0x20, 0x2000));
    assert_eq!(sim.reg(EVT_HEAD), 2 << 4);
    assert_eq!(take(&mut regs, &mut log), None);
}

#[test]
fn reads_around_the_end_of_the_log() {
    let sim = Sim::default();
    let (mut regs, mut log, _pages) = on(&sim);
    // 300 events, 100 at a time, go around the log's 256 entries.
    for round in 0..3 {
        for device in round * 100..(round + 1) * 100 {
            sim.log_event(not_present(device), device << 12);
        }
        for device in round * 100..(round + 1) * 100 {
            assert_eq!(
                take(&mut regs, &mut log),
                fault(device as u16, device << 12)
            );
        }
    }
    assert_eq!(sim.reg(EVT_HEAD), (300 % SLOTS) << 4);
    assert_eq!(take(&mut regs, &mut log), None);
}

#[test]
fn reports_an_overflow_once_it_has_read_every_event_then_logs_again() {
    let sim = Sim::default();
    let (mut regs, mut log, _pages) = on(&sim);
    // With 255 events unread, the log is full: the IOMMU drops the next one.
    for device in 0..SLOTS {
        sim.log_event(not_present(device), 0);
    }
    assert_ne!(sim.reg(STATUS) & EVENT_OVERFLOW, 0);
    for device in 0..SLOTS - 1 {
        assert_eq!(take(&mut regs, &mut log), fault(device as u16, 0));
    }
    let control = sim.reg(CONTROL);
    assert_eq!(take(&mut regs, &mut log), Some(Report::Lost));
    assert_eq!(sim.reg(STATUS) & EVENT_OVERFLOW, 0);
    assert_eq!(sim.reg(CONTROL), control);
    sim.log_event(not_present(0x18), 0x7e000);
    assert_eq!(take(&mut regs, &mut log), fault(0x18, 0x7e000));
    assert_eq!(take(&mut regs, &mut log), None);
}

#[test]
fn reads_what_arrived_with_an_overflow_before_it_restarts_the_log() {
    let sim = Sim::default();
    let (mut regs, mut log, _pages) = on(&sim);
    // Just before hv's first read of the status register, the IOMMU fills the log and drops one
    // more event. hv sees EventOverflow, then a tail that counts every entry, and reads them all
    // before it reports the overflow.
    let burst = (0..SLOTS).map(|device| (not_present(device), 0)).collect();
    sim.before_status.replace(burst);
    for device in 0..SLOTS - 1 {
        assert_eq!(take(&mut regs, &mut log), fault(device as u16, 0));
    }
    assert_eq!(take(&mut regs, &mut log), Some(Report::Lost));
    assert_eq!(take(&mut regs, &mut log), None);
}

#[test]
fn restarts_the_log_even_if_event_log_run_stays_set() {
    let sim = Sim::default();
    let (mut regs, mut log, _pages) = on(&sim);
    sim.evt_run_stuck.set(true);
    sim.set_status(EVENT_OVERFLOW);
    let control = sim.reg(CONTROL);
    assert_eq!(take(&mut regs, &mut log), Some(Report::Lost));
    assert_eq!(sim.reg(STATUS) & EVENT_OVERFLOW, 0);
    assert_eq!(sim.reg(CONTROL), control);
}

/// Even if another device answers hv's reads of the control register, whose BAR the root moved
/// there, the restart leaves the IOMMU on, as hv set it.
#[test]
fn restarts_the_log_with_the_control_register_as_hv_wrote_it() {
    let sim = Sim::default();
    let (mut regs, mut log, _pages) = on(&sim);
    let control = sim.reg(CONTROL);
    assert_eq!(control & regs::CONTROL_ON, regs::CONTROL_ON);
    sim.set_status(EVENT_OVERFLOW);
    sim.control_covered.set(true);
    assert_eq!(take(&mut regs, &mut log), Some(Report::Lost));
    assert_eq!(sim.reg(CONTROL), control);
}

#[test]
fn restarts_the_log_of_an_iommu_that_hv_hasnt_written_yet() {
    let sim = Sim::default();
    (&sim).write64(CONTROL, regs::CONTROL_ON);
    let mut regs = Regs::new(&sim, false);
    regs.restart_events();
    assert_eq!(sim.reg(CONTROL), regs::CONTROL_ON);
}

#[test]
fn ignores_a_tail_beyond_the_log() {
    let sim = Sim::default();
    let (mut regs, mut log, _pages) = on(&sim);
    (&sim).write64(EVT_TAIL, regs::pointer(SLOTS));
    assert_eq!(take(&mut regs, &mut log), None);
    assert_eq!(sim.reg(EVT_HEAD), 0);
}

#[test]
fn says_what_each_report_means() {
    let logged = |lo, hi| Report::Logged(decode(lo, hi));
    let lines = [
        (
            logged(0x2009_0000_0000_0018, 0x7e000),
            "IO_PAGE_FAULT at 0x7e000 by 0x0018: an interrupt request, not present",
        ),
        (
            logged(2 << 60 | 1 << 54 | 1 << 53 | 1 << 52 | 0x18, 0x1234_5000),
            "IO_PAGE_FAULT at 0x12345000 by 0x0018: a write, without permission",
        ),
        (
            logged(1 << 60 | 0x18, 0x1000),
            "ILLEGAL_DEV_TABLE_ENTRY at 0x1000 by 0x0018: a read, its device table entry holds an \
             invalid encoding",
        ),
        (
            logged(3 << 60 | 1 << 57 | 0x18, 0x40_0300),
            "DEV_TAB_HARDWARE_ERROR by 0x0018: a read, a master abort reading the device table at \
             0x400300",
        ),
        (
            logged(4 << 60 | 3 << 57 | 1 << 53 | 0x18, 0x7f_e008),
            "PAGE_TAB_HARDWARE_ERROR by 0x0018: a write, a data error accessing the page table \
             entry at 0x7fe008",
        ),
        (
            logged(8 << 60 | 4 << 57 | 0x18, 0xfdf9_1000),
            "INVALID_DEVICE_REQUEST at 0xfdf91000 by 0x0018: a request, type 0x4",
        ),
        (
            logged(5 << 60, 0x61_0010),
            "event code 0x5: 0x5000000000000000 0x0000000000610010",
        ),
        (
            Report::Lost,
            "dropped events: its event log was full, and hv restarted it",
        ),
    ];
    for (report, line) in lines {
        assert_eq!(report.to_string(), line);
    }
}
