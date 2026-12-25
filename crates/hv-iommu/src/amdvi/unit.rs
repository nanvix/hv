// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! An AMD IOMMU's bring-up registers, its command buffer, and its event log's pointers, and the
//! trusted model of how the IOMMU responds to hv's accesses to them (docs/architecture/boot.md,
//! "AMD-Vi first").
//!
//! Every access is a trusted wrapper (`external_body`), whose specification says how it changes
//! [`Hw`], the state of the IOMMU that hv's proofs track. The order that §2.3.1 and the control
//! register ask for is in their preconditions: hv clears the exclusion range and PerfOptEn, and
//! points the IOMMU at its device table, command buffer, and event log, while the IOMMU is off,
//! and only then turns it on. Once it's on, hv hands it commands through the command buffer's tail
//! pointer, and learns that they have completed from the word that a COMPLETION_WAIT stores
//! ([`Store`], §2.4.1). It reads the events that the IOMMU logs up to the event log's tail pointer,
//! moves the head pointer past them, and restarts the log after an overflow (`events`), none of
//! which changes [`Hw`].

use hv_paging::mem::TableMem;
use vstd::prelude::*;

use super::command::Command;
use super::events::Log;
use super::mmio::Bus;
use super::regs::{
    CMD_BUF, CMD_TAIL, CONTROL, DEV_TAB, EFR, EFR2, EVENT_LOG_EN, EVENT_LOG_INT, EVENT_LOG_RUN,
    EVENT_OVERFLOW, EVT_HEAD, EVT_LOG, EVT_TAIL, EXCL_BASE, EXCL_LIMIT, Features, PERF_OPT,
    PERF_OPT_EN, STATUS, control_on, features, index, pointer,
};

#[cfg(verus_only)]
use super::regs::IOMMU_EN;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The control register's enables that `Regs::quiesce` clears (MMIO 0018h): IommuEn (bit 0),
/// EventLogEn (bit 2), and CmdBufEn (bit 12).
pub const ENABLES: u64 = 0x1005;

/// The status register's Run bits (MMIO 2020h): EventLogRun (bit 3) and CmdBufRun (bit 4).
pub const RUNS: u64 = 0x18;

/// How many times `Regs::quiesce` reads the status register before it gives up.
pub const QUIESCE_POLLS: u32 = 1 << 20;

/// How many times `Regs::restart_events` reads the status register for EventLogRun to clear.
pub const RESTART_POLLS: u32 = 1 << 10;

/// The number of commands in a command buffer of one 4-KByte frame, and the base register's
/// length field for it: 2^8 entries of 16 bytes, the fewest that the field allows (MMIO 0008h).
pub const SLOTS: u64 = 256;

pub const SLOTS_LOG: u64 = 8;

/// The state of an IOMMU that hv's proofs track.
pub struct Hw {
    /// What its Extended Feature Registers report, which never changes.
    pub features: Features,
    /// The control register (MMIO 0018h): as hv found it, then as hv writes it.
    pub control: u64,
    /// The device table, command buffer, and event log base registers (MMIO 0000h, 0008h, and
    /// 0010h), once hv has written them.
    pub dev_tab: Option<u64>,
    pub cmd_buf: Option<u64>,
    pub evt_log: Option<u64>,
    /// hv has cleared the exclusion range's base and limit registers (MMIO 0020h and 0028h).
    pub excl_clear: bool,
    /// hv has cleared PerfOptEn, and then read it clear (MMIO 016Ch, bit 13).
    pub perf_opt_clear: bool,
    /// hv cleared the enables and then saw the Run bits clear, which they stay while the enables
    /// are clear (§2.4, §2.5): the IOMMU has stopped fetching commands and writing events.
    pub quiet: bool,
    /// The command buffer's tail pointer (MMIO 2008h), as the entry that hv writes next, once hv
    /// has written the base, which resets it to 0 (§2.4).
    pub tail: u64,
    /// The commands that hv has handed the IOMMU, in order, which is the order in which it fetches
    /// them, never fetching one twice (§2.4). A new base would keep them and `finished`, as VT-d's
    /// model keeps its descriptors when the queue turns off: a COMPLETION_WAIT that the IOMMU
    /// fetched may still store, and its store stays accounted for.
    pub submitted: Seq<Command>,
    /// Where the COMPLETION_WAITs among them that have finished are in `submitted`: each finishes
    /// once the commands since the previous COMPLETION_WAIT have completed (§2.4.1). The model
    /// counts one finished only once its store, which it makes once, is done.
    pub finished: Set<int>,
}

/// Whether the IOMMU is off and quiet: IommuEn, CmdBufEn, and EventLogEn clear, so that it
/// translates nothing, reads no commands, and writes no events (MMIO 0018h), and the Run bits seen
/// clear since, so that hv may change the command buffer's and the event log's registers (§2.4,
/// §2.5).
pub open spec fn off(hw: Hw) -> bool {
    hw.control & ENABLES == 0 && hw.quiet
}

/// Whether hv may turn the IOMMU on: it's off, its exclusion range is clear, so is PerfOptEn where
/// it has the register (PerfOptSup), and it knows hv's device table, command buffer, and event log
/// (§2.3.1, §3.4.9).
pub open spec fn ready(hw: Hw) -> bool {
    &&& off(hw)
    &&& hw.excl_clear
    &&& (hw.features.perf_opt_sup ==> hw.perf_opt_clear)
    &&& hw.dev_tab is Some
    &&& hw.cmd_buf is Some
    &&& hw.evt_log is Some
}

/// An IOMMU's registers, through a bus.
pub struct Regs<B: Bus> {
    bus: B,
    efr_sup: bool,
    /// The control register as hv wrote it last, or as `new` found it, which `restart_events`
    /// repeats. Once the root runs, hv doesn't read the register for it: the root can move a
    /// device's BAR over the IOMMU's registers, and then the device may answer
    /// (docs/threat-model.md).
    control: u64,
    // Only ghost code reads the model, and plain builds erase it.
    #[allow(dead_code)]
    hw: Ghost<Hw>,
    #[allow(dead_code)]
    evt_heads: Ghost<Seq<u64>>,
}

/// A tail pointer that hv read from an IOMMU's event log tail register (`Regs::evt_tail`), which
/// only that read makes, with the event log base register's value in the model when hv read it.
pub struct Tail {
    index: u64,
    #[allow(dead_code)]
    log: Ghost<Option<u64>>,
}

impl Tail {
    pub closed spec fn spec_index(&self) -> u64 {
        self.index
    }

    /// The event log base register's value in the model when hv read the tail.
    pub closed spec fn spec_log(&self) -> Option<u64> {
        self.log@
    }

    /// The entry that the tail pointer pointed at.
    pub fn index(&self) -> (i: u64)
        ensures
            i == self.spec_index(),
    {
        self.index
    }
}

impl<B: Bus> Regs<B> {
    pub closed spec fn hw(&self) -> Hw {
        self.hw@
    }

    /// The heads that hv wrote to the event log's head pointer register, in order (`set_evt_head`).
    pub closed spec fn evt_heads(&self) -> Seq<u64> {
        self.evt_heads@
    }

    /// Takes over the IOMMU whose registers `bus` reaches, where `efr_sup` says whether its
    /// capability header reports the Extended Feature Registers (Capability Offset 00h's
    /// EFRSup). hv hasn't written any of its registers yet, so it hasn't handed it any command.
    #[verifier::external_body]
    pub fn new(bus: B, efr_sup: bool) -> (regs: Self)
        ensures
            regs.hw().dev_tab is None,
            regs.hw().cmd_buf is None,
            regs.hw().evt_log is None,
            !regs.hw().excl_clear,
            !regs.hw().perf_opt_clear,
            !regs.hw().quiet,
            regs.hw().submitted.len() == 0,
            regs.hw().finished == Set::<int>::empty(),
    {
        let control = bus.read64(CONTROL);
        Regs { bus, efr_sup, control, hw: Ghost::assume_new(), evt_heads: Ghost::assume_new() }
    }

    /// Reads what the Extended Feature Registers report, or 0 for both where the IOMMU has none:
    /// the registers are reserved then, and may read anything (MMIO 0030h and 01A0h).
    #[verifier::external_body]
    pub fn features(&self) -> (f: Features)
        ensures
            f == self.hw().features,
    {
        if self.efr_sup {
            features(self.bus.read64(EFR), self.bus.read64(EFR2))
        } else {
            features(0, 0)
        }
    }

    /// Reads the control register, which only software changes (MMIO 0018h).
    #[verifier::external_body]
    pub fn control(&self) -> (c: u64)
        ensures
            c == self.hw().control,
    {
        self.bus.read64(CONTROL)
    }

    /// Reads the status register, which the IOMMU changes on its own (MMIO 2020h).
    #[verifier::external_body]
    pub fn status(&self) -> u64 {
        self.bus.read64(STATUS)
    }

    /// Reads the event log's tail pointer register (MMIO 2018h): the entry that the IOMMU writes
    /// next, from EventTailPtr (bits 18:4). The IOMMU moves it on its own, past each event that it
    /// has written, rolling over at the end of the log, and never onto the head pointer: the log
    /// is full with every entry but one unread (§2.5). The read has no side effect and leaves the
    /// model's state alone. The tail carries the event log base register's value in the model,
    /// which names the log whose tail it is.
    #[verifier::external_body]
    pub fn evt_tail(&self) -> (t: Tail)
        ensures
            t.spec_index() < 0x8000,
            t.spec_log() == self.hw().evt_log,
    {
        Tail { index: index(self.bus.read64(EVT_TAIL)), log: Ghost::assume_new() }
    }

    /// Writes the event log's head pointer register (MMIO 2010h) with the head that `log` tracks:
    /// an entry of the log, whose base register gives it `SLOTS` entries, one past the entry that
    /// hv read last, while the tail that it had read was elsewhere (`Log::moved`). The IOMMU moves
    /// the tail only forward and never onto the head, so the head doesn't pass the tail, and the
    /// IOMMU may write the entry that hv read again (§2.5). Only `events::take` moves a log's
    /// head, and `Log::new`'s caller vouches that nothing else writes the register. The write,
    /// uncached, doesn't pass hv's earlier reads of the entry (APM Vol. 2 §7.4.2, Table 7-4's rule
    /// c). Only software writes the register; the IOMMU keeps it, but for a write of the base
    /// register, which clears it. The model's state doesn't change, and the heads that hv wrote gain
    /// the log's.
    #[verifier::external_body]
    pub(super) fn set_evt_head(&mut self, log: &Log)
        requires
            log.wf(),
            log.moved(),
            old(self).hw().evt_log matches Some(r) && super::regs::spec::log_len(r) == SLOTS_LOG
                && super::regs::spec::log_base_of(r) == log.spec_addr(),
        ensures
            final(self).hw() == old(self).hw(),
            final(self).evt_heads() == old(self).evt_heads().push(log.spec_head()),
    {
        self.bus.write64(EVT_HEAD, pointer(log.head()))
    }

    /// Restarts the event log after it overflowed (§2.5.1): writes the control register with
    /// EventLogEn clear and its other bits as hv wrote them, reads the status register until
    /// EventLogRun is clear, at most `RESTART_POLLS` times, clears EventOverflow (write 1 to
    /// clear), and writes the control register back, with EventLogEn set, which, with IommuEn set,
    /// clears EventOverflow and sets EventLogRun (MMIO 0018h): the IOMMU logs events again, into
    /// the entries that hv has read. *Reading:* §2.5.1 has software wait for EventLogRun to clear
    /// before it clears EventLogEn, while the status register lets EventLogRun stay set with
    /// EventOverflow (MMIO 2020h); hv clears EventLogEn first, as `quiesce` does, which changes
    /// none of the event log's registers, so it carries on even if EventLogRun stays set. The
    /// control register ends as hv wrote it, CmdBufEn set, which also restarts a command buffer
    /// that halted (a write of 1 has no effect only while CmdBufRun is set): the IOMMU may then go
    /// on with the commands that hv handed it, which the model's progress already allows. The
    /// model's state doesn't change, nor do the heads that hv wrote.
    #[verifier::external_body]
    pub(super) fn restart_events(&mut self)
        requires
            old(self).hw().control & IOMMU_EN != 0,
            old(self).hw().control & EVENT_LOG_EN != 0,
        ensures
            final(self).hw() == old(self).hw(),
            final(self).evt_heads() == old(self).evt_heads(),
    {
        self.bus.write64(CONTROL, self.control & !EVENT_LOG_EN);
        let mut polls = 0;
        while polls < RESTART_POLLS && self.bus.read64(STATUS) & EVENT_LOG_RUN != 0 {
            polls += 1;
        }
        self.bus.write64(STATUS, EVENT_OVERFLOW);
        self.bus.write64(CONTROL, self.control)
    }

    /// Quiesces an IOMMU that isn't on, as §2.4's and §2.5's restart procedures do: writes the
    /// control register with IommuEn, CmdBufEn, and EventLogEn clear and its other bits as read,
    /// then reads the status register until CmdBufRun and EventLogRun are both clear, at most
    /// `QUIESCE_POLLS` times, and clears a stale EventOverflow and EventLogInt (write 1 to clear),
    /// which firmware's logging may have left set: QEMU's IOMMU ignores a new event log base while
    /// EventLogInt is set. It returns whether the Run bits cleared; if not, the caller refuses the
    /// IOMMU. hv never quiesces an IOMMU that firmware left on: that would open a window for DMA,
    /// so hv refuses it instead.
    #[verifier::external_body]
    pub fn quiesce(&mut self) -> (quiet: bool)
        requires
            old(self).hw().control & 1 == 0,
        ensures
            final(self).hw() == (Hw {
                control: old(self).hw().control & !ENABLES,
                quiet,
                ..old(self).hw()
            }),
    {
        self.control = self.bus.read64(CONTROL) & !ENABLES;
        self.bus.write64(CONTROL, self.control);
        let mut polls = 0;
        while polls < QUIESCE_POLLS {
            if self.bus.read64(STATUS) & RUNS == 0 {
                self.bus.write64(STATUS, EVENT_OVERFLOW | EVENT_LOG_INT);
                return true;
            }
            polls += 1;
        }
        false
    }

    /// Clears the exclusion range's base and limit registers, which turns it off (ExEn and Allow
    /// clear), while the IOMMU is off (MMIO 0020h and 0028h). That holds outside SNP, which hv
    /// doesn't enable: there, 0020h holds the completion store's base, locked.
    #[verifier::external_body]
    pub fn clear_exclusion(&mut self)
        requires
            off(old(self).hw()),
        ensures
            final(self).hw() == (Hw { excl_clear: true, ..old(self).hw() }),
    {
        self.bus.write64(EXCL_BASE, 0);
        self.bus.write64(EXCL_LIMIT, 0)
    }

    /// Reads the Performance Optimization Control Register (MMIO 016Ch), which only software
    /// changes, where the IOMMU has it (PerfOptSup). The read has no side effect.
    #[verifier::external_body]
    pub fn perf_opt(&self) -> u32
        requires
            self.hw().features.perf_opt_sup,
    {
        self.bus.read32(PERF_OPT)
    }

    /// Clears PerfOptEn while the IOMMU is off, where it has the register (PerfOptSup), by
    /// writing 0 to the register, whose other bits are reserved, which software writes as 0 (§3).
    /// With PerfOptEn set, privileged integrated devices, such as GPUs, would reach system memory
    /// without the IOMMU (§3.4.9). Returns whether it then reads clear; if not, the caller
    /// refuses the IOMMU.
    #[verifier::external_body]
    pub fn clear_perf_opt(&mut self) -> (clear: bool)
        requires
            off(old(self).hw()),
            old(self).hw().features.perf_opt_sup,
        ensures
            final(self).hw() == (Hw { perf_opt_clear: clear, ..old(self).hw() }),
    {
        self.bus.write32(PERF_OPT, 0);
        self.bus.read32(PERF_OPT) & PERF_OPT_EN == 0
    }

    /// Writes the device table base register `r` while the IOMMU is off (MMIO 0000h).
    #[verifier::external_body]
    pub fn set_dev_tab(&mut self, r: u64)
        requires
            off(old(self).hw()),
        ensures
            final(self).hw() == (Hw { dev_tab: Some(r), ..old(self).hw() }),
    {
        self.bus.write64(DEV_TAB, r)
    }

    /// Writes the command buffer base register `r`, whose length field is a valid one, while the
    /// IOMMU is off, which also resets the command buffer's head and tail pointers to 0 (MMIO
    /// 0008h, §2.4).
    #[verifier::external_body]
    pub fn set_cmd_buf(&mut self, r: u64)
        requires
            off(old(self).hw()),
            8 <= super::regs::spec::log_len(r) <= 15,
        ensures
            final(self).hw() == (Hw { cmd_buf: Some(r), tail: 0, ..old(self).hw() }),
    {
        self.bus.write64(CMD_BUF, r)
    }

    /// Writes the event log base register `r`, whose length field is a valid one, while the IOMMU
    /// is off, which also clears the event log's head and tail pointers (MMIO 0010h, §2.5).
    #[verifier::external_body]
    pub fn set_evt_log(&mut self, r: u64)
        requires
            off(old(self).hw()),
            8 <= super::regs::spec::log_len(r) <= 15,
        ensures
            final(self).hw() == (Hw { evt_log: Some(r), ..old(self).hw() }),
    {
        self.bus.write64(EVT_LOG, r)
    }

    /// Turns the IOMMU on, with its event log and command buffer, by writing `control_on` of the
    /// control register as read (MMIO 0018h). It's ready: §2.3.1 asks for the bases before IommuEn,
    /// CmdBufEn, and EventLogEn, which all change from 0 to 1 here, so that the event log starts.
    #[verifier::external_body]
    pub fn turn_on(&mut self)
        requires
            ready(old(self).hw()),
        ensures
            final(self).hw() == (Hw {
                control: super::regs::spec::control_on(old(self).hw().control),
                ..old(self).hw()
            }),
    {
        self.control = control_on(self.bus.read64(CONTROL));
        self.bus.write64(CONTROL, self.control)
    }

    /// Writes the command buffer's tail pointer register (MMIO 2008h): hands the IOMMU the
    /// commands that `queue` holds in the entries from the tail up to entry `tail`, each one that
    /// `command::spec::decode` decodes, and each COMPLETION_WAIT among them storing to `store`,
    /// which is in system memory. The IOMMU runs, and has fetched every command that hv
    /// handed it before, so hv overwrote none that it may still fetch: the last of them, a
    /// COMPLETION_WAIT, has finished, and the IOMMU fetches commands in order, never fetching one
    /// twice (§2.4). Its head pointer is at the old tail then, and the new tail, fewer than
    /// `SLOTS` entries on, stays short of it, as MMIO 2008h requires. With `clear`, it first
    /// zeroes the store's word, once every COMPLETION_WAIT to it has finished, and so stored
    /// (`settled`): only the new ones store to it from then on. A fence then orders hv's earlier
    /// writes to memory, the word, the command buffer and the tables alike, before the write to
    /// the register.
    ///
    /// # Safety
    ///
    /// `queue` holds the frame that the command buffer's base names, which the IOMMU reads
    /// coherently (§2.4). Until the IOMMU has fetched the commands, nothing changes their entries,
    /// and the frame stays the command buffer's. `Store::new` set `store` up for the
    /// COMPLETION_WAITs submitted through these registers alone, and hv uses its word for nothing
    /// else until they finish.
    #[verifier::external_body]
    pub unsafe fn submit<M: TableMem>(
        &mut self,
        queue: &M,
        tail: u64,
        store: &mut Store,
        clear: bool,
    )
        requires
            spec::running(old(self).hw()),
            spec::fetched(old(self).hw()),
            tail < SLOTS,
            spec::holds_queue(queue, spec::ring(old(self).hw())),
            forall|i: int|
                0 <= i < spec::slots(old(self).hw().tail, tail) ==> super::command::spec::decode(
                    #[trigger] spec::queued(
                        queue.contents()[spec::ring(old(self).hw())],
                        old(self).hw().tail,
                        tail,
                    )[i],
                ) is Some,
            spec::stores_to(
                spec::queued(
                    queue.contents()[spec::ring(old(self).hw())],
                    old(self).hw().tail,
                    tail,
                ),
                old(store).spec_addr(),
            ),
            clear ==> spec::settled(old(self).hw(), old(store).spec_addr()),
        ensures
            final(self).hw() == (Hw {
                tail,
                submitted: old(self).hw().submitted + spec::queued(
                    queue.contents()[spec::ring(old(self).hw())],
                    old(self).hw().tail,
                    tail,
                ),
                ..old(self).hw()
            }),
            final(store).spec_addr() == old(store).spec_addr(),
            final(store).spec_from() == if clear {
                old(self).hw().submitted.len() as int
            } else {
                old(store).spec_from()
            },
    {
        // The IOMMU reads the command buffer itself, at its base, and stores to the word itself.
        let _ = queue;
        if clear {
            // SAFETY: `Store::new`'s caller guarantees that `va` maps the word, to which no
            // COMPLETION_WAIT stores again (`settled`).
            unsafe { core::ptr::write_volatile(store.va as *mut u64, 0) };
        }
        core::sync::atomic::fence(core::sync::atomic::Ordering::SeqCst);
        self.bus.write64(CMD_TAIL, pointer(tail))
    }

    /// Reads the completion store `store`, while the IOMMU may progress. A value other than 0 is
    /// the data of one of the COMPLETION_WAITs that hv handed the IOMMU through these registers
    /// since the word was last zeroed (`Store::spec_from`), which has finished. Each of those
    /// stores data below 2^32, so the word's upper 4 bytes stay 0: a read that sees the IOMMU's
    /// 8-byte store as two halves still reads 0 or one COMPLETION_WAIT's data, as long as it sees
    /// each aligned 4-byte half whole, as VT-d's status words are seen. To tell which
    /// COMPLETION_WAIT finished, the caller gives each a distinct, nonzero datum.
    ///
    /// # Safety
    ///
    /// No COMPLETION_WAIT stores to the word but those that hv handed the IOMMU through these
    /// registers since `Store::new` zeroed it, and nothing else writes it.
    #[verifier::external_body]
    pub unsafe fn wait_store(&mut self, store: &Store) -> (value: u64)
        requires
            spec::fresh(
                old(self).hw().submitted,
                store.spec_from(),
                store.spec_addr(),
                0x1_0000_0000,
            ),
        ensures
            spec::progress(old(self).hw(), final(self).hw()),
            value == 0 || spec::waited(
                final(self).hw(),
                store.spec_from(),
                store.spec_addr(),
                value,
            ),
    {
        store.read()
    }
}

/// An 8-byte word in hv's memory, to which COMPLETION_WAITs store (§2.4.1).
pub struct Store {
    va: usize,
    addr: u64,
    // Only ghost code reads it, and plain builds erase it.
    #[allow(dead_code)]
    from: Ghost<int>,
}

impl Store {
    pub closed spec fn spec_addr(&self) -> u64 {
        self.addr
    }

    /// How many commands hv had handed the IOMMU when the word was last zeroed: of the
    /// COMPLETION_WAITs that store to it, only those from then on may still store.
    pub closed spec fn spec_from(&self) -> int {
        self.from@
    }

    /// The word at physical address `addr`, which `va` maps: 8-byte aligned and below 2^52, as a
    /// COMPLETION_WAIT's store address is (Table 34). It starts at 0.
    ///
    /// # Safety
    ///
    /// `va` maps the word for as long as the store is used. The word lies in system memory, in an
    /// hv frame that no device and no partition can write, and only the COMPLETION_WAITs that hv
    /// hands an IOMMU from now on, all through one `Regs`, store to it.
    #[verifier::external_body]
    pub unsafe fn new(va: usize, addr: u64) -> (store: Store)
        requires
            addr & 7 == 0,
            addr < 0x10_0000_0000_0000,
        ensures
            store.spec_addr() == addr,
            store.spec_from() == 0,
    {
        // SAFETY: the caller guarantees that `va` maps the word, which only hv and the IOMMU
        // access.
        unsafe { core::ptr::write_volatile(va as *mut u64, 0) };
        Store { va, addr, from: Ghost::assume_new() }
    }

    pub fn addr(&self) -> (addr: u64)
        ensures
            addr == self.spec_addr(),
    {
        self.addr
    }

    #[verifier::external_body]
    fn read(&self) -> u64 {
        // SAFETY: `new`'s caller guarantees that `va` maps the word.
        unsafe { core::ptr::read_volatile(self.va as *const u64) }
    }
}

} // verus!
