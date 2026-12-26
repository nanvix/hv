// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A simulated remapping unit for host tests, with the capabilities of QEMU's intel-iommu
//! (docs/nested-probe.md). It completes each command at once, unless it's stuck. It has QEMU's
//! one fault-recording register, or the CAP_REG.NFR + 1 that a test gives it. Its invalidation
//! queue and status words are host memory ([`Pages`], [`Word`]): a "physical address" is a host
//! address.

use std::alloc::{Layout, alloc_zeroed, dealloc};
use std::boxed::Box;
use std::cell::{Cell, RefCell};
use std::vec::Vec;

use hv_paging::mem::FrameAlloc;

use super::*;

/// The DMAR's Host Address Width, VER_REG, CAP_REG, and ECAP_REG of QEMU's intel-iommu.
pub const QEMU_HAW_FIELD: u8 = 47;

/// QEMU's host address width, in bits.
pub const QEMU_HAW: u64 = QEMU_HAW_FIELD as u64 + 1;

pub const QEMU_VER: u32 = 0x10;

pub const QEMU_CAP: u64 = 0x80d2_008c_222f_0606;

pub const QEMU_ECAP: u64 = 0xf42;

/// QEMU's fault-recording register (CAP_REG.FRO), where the unit's records start.
pub const QEMU_FRCD: usize = 0x220;

/// The most fault-recording registers that this simulated unit can have, the longest array that
/// `Default` covers. CAP_REG.NFR allows up to 256.
const MAX_FRCDS: usize = 32;

/// FSTS_REG.PPF, and FRI: the fault-recording register that the first pending fault went to.
const PPF: u32 = 1 << 1;

const FRI: u32 = 0xff << 8;

/// FECTL_REG.IP: a fault event is pending. Software can't write it.
pub const IP: u32 = 1 << 30;

#[derive(Default)]
pub struct Sim {
    pub gsts: Cell<u32>,
    pub rtaddr: Cell<u64>,
    /// The root table that the unit translates with.
    pub rta: Cell<u64>,
    /// The unit leaves every command in progress.
    pub stuck: Cell<bool>,
    /// The values written to GCMD_REG, in order.
    pub commands: RefCell<Vec<u32>>,
    pub fsts: Cell<u32>,
    /// The fault-recording registers, the first CAP_REG.NFR + 1 of which the unit has: their low
    /// and high halves.
    pub frcd: [Cell<(u64, u64)>; MAX_FRCDS],
    /// The fault-recording register that the unit fills next. It stays put once address and
    /// interrupt translation are both off, where §7.2.1 sends a unit's back to the first.
    pub next_frcd: Cell<usize>,
    /// IQA_REG, and the queue's head and tail slots.
    pub iqa: Cell<u64>,
    pub head: Cell<u64>,
    pub tail: Cell<u64>,
    /// Whether the last descriptor that the unit fetched was a wait, which QEMU requires before
    /// it turns its queue off.
    pub last_wait: Cell<bool>,
    /// The descriptors that the unit completed, in order.
    pub completed: RefCell<Vec<Descriptor>>,
    /// FECTL_REG.
    pub fectl: Cell<u32>,
    /// PMEN_REG, and capabilities that the unit has beyond QEMU's, and QEMU's that it lacks.
    pub pmen: Cell<u32>,
    pub extra_cap: Cell<u64>,
    pub missing_cap: Cell<u64>,
    /// How many reads of PMEN_REG still see PRS as it was once EPM changes, before the protected
    /// memory regions are on or off as asked: `u32::MAX` keeps PRS as it is for good.
    pub prs_reads: Cell<u32>,
}

impl Sim {
    /// Records a fault from the requester in `hi`'s bits 15:0, as QEMU does: it drops the fault
    /// while FSTS_REG.PFO is set, or while a record holds a fault from the same requester; it
    /// sets PFO if the record that it fills next holds another requester's fault; and otherwise
    /// it fills that record, sets FSTS_REG.PPF (and FRI, to name the record, if PPF was clear),
    /// and moves on to the following record, wrapping around.
    pub fn record_fault(&self, lo: u64, hi: u64) {
        let records = self.records();
        let next = self.next_frcd.get();
        let folded = records
            .iter()
            .filter_map(pending)
            .any(|held| held & 0xffff == hi & 0xffff);
        if self.fsts.get() & PFO != 0 || folded {
            return;
        }
        if pending(&records[next]).is_some() {
            self.fsts.set(self.fsts.get() | PFO);
            return;
        }
        records[next].set((lo, hi | 1 << 63));
        if self.fsts.get() & PPF == 0 {
            let fri = (next as u32) << 8;
            self.fsts.set(self.fsts.get() & !FRI | fri | PPF);
        }
        self.next_frcd.set((next + 1) % records.len());
    }

    /// Whether PMEN_REG.PRS has yet to follow EPM.
    fn pmen_pending(&self) -> bool {
        self.pmen.get() >> 31 != self.pmen.get() & PRS
    }

    /// CAP_REG.
    fn cap(&self) -> u64 {
        (QEMU_CAP | self.extra_cap.get()) & !self.missing_cap.get()
    }

    /// The unit's fault-recording registers: CAP_REG.NFR + 1 of them.
    fn records(&self) -> &[Cell<(u64, u64)>] {
        let n = (self.cap() >> 40 & 0xff) as usize + 1;
        assert!(n <= MAX_FRCDS, "{n} fault-recording registers");
        &self.frcd[..n]
    }

    /// The fault-recording register that holds byte `offset` of the registers, if any, and the
    /// byte's offset within it.
    fn record_at(&self, offset: usize) -> Option<(&Cell<(u64, u64)>, usize)> {
        let byte = offset.checked_sub(QEMU_FRCD)?;
        Some((self.records().get(byte / 16)?, byte % 16))
    }
}

/// The high half of the fault-recording register `record`, if it holds a fault (F, bit 127).
fn pending(record: &Cell<(u64, u64)>) -> Option<u64> {
    let (_, hi) = record.get();
    (hi >> 63 != 0).then_some(hi)
}

impl sealed::Sealed for &Sim {}

impl Bus for &Sim {
    fn read32(&self, offset: usize) -> u32 {
        match offset {
            VER => QEMU_VER,
            GSTS => self.gsts.get(),
            FSTS => self.fsts.get(),
            FECTL => self.fectl.get(),
            PMEN => {
                let value = self.pmen.get();
                // PRS hasn't followed EPM yet: this read counts towards `prs_reads`.
                if self.pmen_pending() {
                    match self.prs_reads.get() {
                        u32::MAX => {}
                        0 | 1 => {
                            self.prs_reads.set(0);
                            self.pmen.set(value & !PRS | value >> 31);
                        }
                        left => self.prs_reads.set(left - 1),
                    }
                }
                value
            }
            _ => panic!("32-bit read of {offset:#x}"),
        }
    }

    fn read64(&self, offset: usize) -> u64 {
        match offset {
            CAP => self.cap(),
            ECAP => QEMU_ECAP,
            IQH => self.head.get() << 4,
            IQT => self.tail.get() << 4,
            IQA => self.iqa.get(),
            _ => match self.record_at(offset) {
                Some((record, 0)) => record.get().0,
                Some((record, 8)) => record.get().1,
                _ => panic!("64-bit read of {offset:#x}"),
            },
        }
    }

    fn write32(&self, offset: usize, value: u32) {
        match offset {
            GCMD => {
                // Software submits no other command until PRS has followed EPM (§6.9).
                assert!(!self.pmen_pending(), "GCMD written while PRS follows EPM");
                self.command(value)
            }
            FSTS => self.fsts.set(self.fsts.get() & !(value & PFO)),
            FECTL => {
                // Software writes the reserved bits 29:0 back as it reads them (§11.2).
                let held = self.fectl.get();
                let reserved = !(IM | IP);
                assert_eq!(value & reserved, held & reserved, "FECTL {value:#x}");
                self.fectl.set(value & !IP | held & IP);
            }
            PMEN => {
                // Software writes the reserved bits 30:1 back as it reads them (§11.2), and can't
                // write PRS. It writes EPM again only once PRS has followed it.
                let held = self.pmen.get();
                let reserved = !(EPM | PRS);
                assert_eq!(value & reserved, held & reserved, "PMEN {value:#x}");
                assert!(!self.pmen_pending(), "PMEN written while PRS follows EPM");
                // hv turns the regions off only once translation is on (GSTS_REG.TES).
                assert!(
                    value & EPM != 0 || self.gsts.get() & TE != 0,
                    "PMEN cleared before translation is on"
                );
                // PRS follows EPM, unless the unit is stuck. Once EPM clears, PRS stays set for
                // `prs_reads` reads.
                if !self.stuck.get() {
                    let prs = (value >> 31) | u32::from(self.prs_reads.get() != 0);
                    self.pmen.set(value & !PRS | prs);
                }
            }
            _ => match self.record_at(offset) {
                Some((record, 12)) => {
                    assert_eq!(value, 1 << 31, "FRCD write {value:#x}");
                    let (lo, hi) = record.get();
                    record.set((lo, hi & !(1 << 63)));
                    // PPF stays set while another record holds a fault.
                    if self.records().iter().all(|r| pending(r).is_none()) {
                        self.fsts.set(self.fsts.get() & !PPF);
                    }
                }
                _ => panic!("32-bit write of {offset:#x}"),
            },
        }
    }

    fn write64(&self, offset: usize, value: u64) {
        match offset {
            RTADDR => self.rtaddr.set(value),
            IQA => {
                assert_eq!(self.gsts.get() & QIE, 0, "IQA write with QIE set");
                self.iqa.set(value);
            }
            IQT => {
                assert_eq!(value & !0xff0, 0, "IQT {value:#x}");
                self.tail.set(value >> 4);
                self.fetch();
            }
            _ => panic!("64-bit write of {offset:#x}"),
        }
    }
}

impl Sim {
    fn command(&self, value: u32) {
        self.commands.borrow_mut().push(value);
        let status = self.gsts.get();
        let changed = (value ^ status) & ENABLES;
        let srtp = value & SRTP != 0;
        assert_eq!(
            value & !(ENABLES | SRTP),
            0,
            "GCMD {value:#x}: unknown command"
        );
        assert!(
            changed.count_ones() + u32::from(srtp) <= 1,
            "GCMD {value:#x}: two commands"
        );
        if changed & value & QIE != 0 {
            // QEMU warns of a queue enabled with a tail other than 0, against the spec.
            assert_eq!(
                self.tail.get(),
                0,
                "QIE set with IQT {:#x}",
                self.tail.get()
            );
            self.head.set(0);
        }
        if changed & QIE != 0 && value & QIE == 0 {
            // QEMU keeps a queue on unless it has fetched every descriptor, the last of them a
            // wait.
            if self.head.get() != self.tail.get() || !self.last_wait.get() {
                return;
            }
            self.head.set(0);
        }
        if srtp {
            self.gsts.set(status & !SRTP);
            if !self.stuck.get() {
                self.rta.set(self.rtaddr.get());
                self.gsts.set(status | SRTP);
            }
        } else if !self.stuck.get() {
            self.gsts.set(status ^ changed);
        }
    }

    /// Completes the descriptors from the head up to the tail, unless the unit is stuck.
    fn fetch(&self) {
        if self.gsts.get() & QIE == 0 || self.stuck.get() {
            return;
        }
        while self.head.get() != self.tail.get() {
            let at = (self.iqa.get() + 16 * self.head.get()) as *const u64;
            // SAFETY: tests put the queue in host memory that they own, at its host address.
            let d = unsafe {
                Descriptor {
                    lo: core::ptr::read_volatile(at),
                    hi: core::ptr::read_volatile(at.add(1)),
                }
            };
            match d.lo & 0xf {
                1 | 2 => {}
                5 => {
                    assert_ne!(d.lo & 1 << 5, 0, "wait {d:x?} without a status write");
                    // SAFETY: as for the queue.
                    unsafe {
                        core::ptr::write_volatile((d.hi & !3) as *mut u32, (d.lo >> 32) as u32)
                    }
                }
                _ => panic!("descriptor {d:x?}"),
            }
            self.last_wait.set(d.lo & 0xf == 5);
            self.completed.borrow_mut().push(d);
            self.head.set((self.head.get() + 1) % SLOTS);
        }
    }
}

const PAGE: Layout = match Layout::from_size_align(0x1000, 0x1000) {
    Ok(layout) => layout,
    Err(_) => panic!("page layout"),
};

/// Table memory in host pages, which the simulated unit reads at their host addresses.
pub struct Pages(Vec<u64>);

impl Pages {
    /// Memory with one zeroed page, and the page's address.
    pub fn one() -> (Pages, u64) {
        // SAFETY: `PAGE` isn't zero-sized.
        let page = unsafe { alloc_zeroed(PAGE) } as u64;
        assert_ne!(page, 0, "out of memory");
        (Pages(Vec::from([page])), page)
    }

    fn entry(&self, frame: u64, index: u64) -> *mut u64 {
        assert!(self.0.contains(&frame) && index < 512);
        (frame + 8 * index) as *mut u64
    }
}

impl TableMem for Pages {
    fn read(&self, frame: u64, index: u64) -> u64 {
        // SAFETY: the entry lies in a page that `self` owns.
        unsafe { core::ptr::read_volatile(self.entry(frame, index)) }
    }

    fn write(&mut self, frame: u64, index: u64, entry: u64) {
        // SAFETY: as for `read`.
        unsafe { core::ptr::write_volatile(self.entry(frame, index), entry) }
    }

    fn adopt(&mut self, _: u64) {
        unreachable!("tests don't adopt frames");
    }

    fn forget(&mut self, _: u64) {
        unreachable!("tests don't forget frames");
    }
}

impl Drop for Pages {
    fn drop(&mut self) {
        for &page in &self.0 {
            // SAFETY: `one` allocated the page with `PAGE`.
            unsafe { dealloc(page as *mut u8, PAGE) }
        }
    }
}

/// A frame allocator over host pages: frame `f` is the page at host address `f`. It hands out at
/// most `limit` pages at a time.
pub struct HostFrames {
    pages: Vec<u64>,
    limit: usize,
}

/// Whether the host has `clflush` (CPUID.01H:EDX\[19\]), which a `VtdMem` that flushes its
/// writes needs.
pub fn host_clflush() -> bool {
    hv_intrinsics::cpu::cpuid(1, 0).edx & (1 << 19) != 0
}

impl HostFrames {
    pub fn new(limit: usize) -> HostFrames {
        HostFrames {
            pages: Vec::new(),
            limit,
        }
    }

    /// The pages that the allocator handed out and that haven't come back.
    pub fn pages(&self) -> &[u64] {
        &self.pages
    }
}

impl FrameAlloc for HostFrames {
    fn alloc(&mut self) -> Option<u64> {
        if self.pages.len() == self.limit {
            return None;
        }
        // SAFETY: `PAGE` isn't zero-sized.
        let page = unsafe { alloc_zeroed(PAGE) } as u64;
        assert_ne!(page, 0, "out of memory");
        self.pages.push(page);
        Some(page)
    }

    fn release(&mut self, frame: u64) {
        let i = self
            .pages
            .iter()
            .position(|&p| p == frame)
            .expect("unknown frame");
        self.pages.swap_remove(i);
        // SAFETY: `alloc` allocated the page with `PAGE`.
        unsafe { dealloc(frame as *mut u8, PAGE) }
    }
}

impl Drop for HostFrames {
    fn drop(&mut self) {
        for &page in &self.pages {
            // SAFETY: `alloc` allocated the page with `PAGE`.
            unsafe { dealloc(page as *mut u8, PAGE) }
        }
    }
}

/// A status word in host memory. It must outlive the queue that names it.
pub struct Word(*mut u32);

impl Word {
    /// A word that isn't 0 yet.
    pub fn alloc() -> Word {
        Word(Box::into_raw(Box::new(u32::MAX)))
    }

    pub fn addr(&self) -> u64 {
        self.0 as u64
    }

    pub fn status(&self) -> Status {
        // SAFETY: the word is host memory, which outlives the queue that names it, and the tests
        // name it only in waits that they submit from now on through one set of registers.
        unsafe { Status::new(self.0 as usize, self.addr()) }
    }

    pub fn get(&self) -> u32 {
        // SAFETY: `alloc` allocated the word.
        unsafe { core::ptr::read_volatile(self.0) }
    }
}

impl Drop for Word {
    fn drop(&mut self) {
        // SAFETY: `alloc` allocated the word, and the queue that named it is gone.
        drop(unsafe { Box::from_raw(self.0) });
    }
}
