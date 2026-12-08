// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_paging::mem::TableMem;

use super::*;
use crate::amdvi::command::{all, completion_wait};
use crate::amdvi::mmio::Mmio;
use crate::amdvi::regs::{self, CONTROL_ON, MAPPED};
use crate::amdvi::sim::{Sim, Word};
use crate::regs::sim::Pages;

#[test]
fn bring_up_clears_the_exclusion_writes_the_bases_and_turns_on_from_the_reset_value() {
    let sim = Sim::default();
    // Coherent and BlkStopMrkEn reset to 1; firmware left its command buffer and event log on,
    // with IommuEn clear, and an exclusion range behind.
    (&sim).write64(CONTROL, (1 << 10) | (1 << 41) | (1 << 12) | (1 << 2));
    (&sim).write64(EXCL_BASE, 0x10_0003);
    (&sim).write64(EXCL_LIMIT, 0x20_0000);
    let mut r = Regs::new(&sim, false);
    assert!(r.quiesce());
    assert_eq!((&sim).read64(CONTROL), (1 << 10) | (1 << 41));
    r.clear_exclusion();
    r.set_dev_tab(regs::dev_tab(0x40_0000));
    r.set_cmd_buf(regs::log_base(0x60_0000, 8));
    r.set_evt_log(regs::log_base(0x61_0000, 8));
    r.turn_on();
    let read = |offset| (&sim).read64(offset);
    assert_eq!((read(EXCL_BASE), read(EXCL_LIMIT)), (0, 0));
    assert_eq!(read(DEV_TAB), 0x40_01ff);
    assert_eq!(read(CMD_BUF), 0x0800_0000_0060_0000);
    assert_eq!(read(EVT_LOG), 0x0800_0000_0061_0000);
    assert_eq!(read(CONTROL), (1 << 41) | CONTROL_ON);
}

#[test]
fn the_features_come_from_the_registers_only_where_the_iommu_has_them() {
    let sim = Sim::default();
    (&sim).write64(EFR, 0x240);
    (&sim).write64(EFR2, 0x800);
    assert_eq!(Regs::new(&sim, true).features(), features(0x240, 0x800));
    assert_eq!(Regs::new(&sim, false).features(), features(0, 0));
}

#[test]
fn quiescing_clears_what_firmware_logged_so_that_the_new_event_log_takes() {
    let sim = Sim::default();
    // QEMU's IOMMU ignores a new event log base while EventLogInt is set. ComWaitInt is set too,
    // so that the assertion below tells the write from its absence.
    let stale = regs::EVENT_LOG_INT | regs::EVENT_OVERFLOW | regs::COM_WAIT_INT;
    (&sim).write64(STATUS, stale);
    assert!(Regs::new(&sim, false).quiesce());
    // The simulated status register keeps the write: the two event bits, write-one-to-clear, and
    // not ComWaitInt, which hv leaves to the command buffer.
    assert_eq!(
        (&sim).read64(STATUS),
        regs::EVENT_LOG_INT | regs::EVENT_OVERFLOW
    );
}

#[test]
fn quiescing_gives_up_while_the_command_buffer_or_the_event_log_still_runs() {
    let sim = Sim::default();
    (&sim).write64(STATUS, RUNS);
    assert!(!Regs::new(&sim, false).quiesce());
}

#[test]
fn submitting_hands_the_iommu_the_commands_and_the_store_reads_what_it_stored() {
    let sim = Sim::default();
    let mut r = Regs::new(&sim, false);
    let (mut pages, frame) = Pages::one();
    r.set_cmd_buf(regs::log_base(frame, SLOTS_LOG));
    r.turn_on();
    let word = Word::alloc();
    let store = word.store();
    // SAFETY: only the COMPLETION_WAIT below stores to the word, which `store` zeroed.
    assert_eq!(unsafe { r.wait_store(&store) }, 0);
    let cmds = [all(), completion_wait(word.addr(), 7)];
    for (i, c) in (0..).zip(cmds) {
        pages.write(frame, 2 * i, c.lo);
        pages.write(frame, 2 * i + 1, c.hi);
    }
    // SAFETY: the page is the command buffer, which the simulated IOMMU reads at its address, and
    // the COMPLETION_WAIT stores to the word.
    unsafe { r.submit(&pages, 2, &store) };
    assert_eq!(sim.reg(CMD_TAIL), 2 << 4);
    assert_eq!(*sim.fetched.borrow(), cmds);
    // SAFETY: as for the first read.
    assert_eq!(unsafe { r.wait_store(&store) }, 7);
    assert_eq!(word.get(), 7);
}

#[test]
#[should_panic(expected = "no AMD IOMMU register")]
fn mmio_refuses_a_register_beyond_the_mapped_bytes() {
    // SAFETY: the access panics in its offset check, before it reaches the address.
    let mmio = unsafe { Mmio::new(0) };
    mmio.read64(MAPPED as usize);
}

#[test]
#[should_panic(expected = "no AMD IOMMU register of 4 bytes at 0x16e")]
fn mmio_refuses_a_misaligned_register() {
    // SAFETY: as above.
    let mmio = unsafe { Mmio::new(0) };
    mmio.read32(0x16e);
}
