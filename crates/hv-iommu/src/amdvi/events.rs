// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The events that an AMD IOMMU writes into its event log, and how hv reads them (§2.5;
//! docs/architecture/boot.md, "AMD-Vi first"). hv polls the log, as it polls VT-d's fault records:
//! it takes the entry at the head pointer while the tail pointer, which the IOMMU moves, is
//! elsewhere, decodes it as hv-hwspec's `amdvi::event` says, and moves the head pointer past it.
//! Once it has read every entry, it reports an overflow of the log, which made the IOMMU drop
//! events, and restarts logging (§2.5.1). hv logs what it reads as it logs VT-d's faults, with the
//! line that `Report`'s `Display` gives.

use core::fmt;

use vstd::prelude::*;

use self::frame::Frame;
use super::mmio::Bus;
use super::regs::EVENT_OVERFLOW;
use super::unit::{Regs, SLOTS, Tail};
use hv_hwspec::amdvi::event::{
    DEV_TAB_HARDWARE_ERROR, ILLEGAL_DEV_TABLE_ENTRY, INVALID_DEVICE_REQUEST, IO_PAGE_FAULT,
    PAGE_TAB_HARDWARE_ERROR,
};

#[cfg(verus_only)]
use super::regs::spec::{log_base_of, log_len};
#[cfg(verus_only)]
use super::regs::{EVENT_LOG_EN, IOMMU_EN};
#[cfg(verus_only)]
use super::unit::SLOTS_LOG;
#[cfg(verus_only)]
use hv_hwspec::amdvi::event::{amdvi_access, amdvi_event};

mod frame;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// What the request that caused an event was (hv-hwspec's `AmdViAccess`): a translation request,
/// an interrupt request, or a memory request, a write (`Some(true)`) or a read (`Some(false)`)
/// where the event says which.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Translation,
    Interrupt,
    Memory(Option<bool>),
}

/// An event that an IOMMU logged (hv-hwspec's `AmdViEvent`): one of the five that a device's
/// request causes, with the device, the address, the request, and the reason, or any other entry
/// as it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    IllegalDte { device: u16, addr: u64, access: Access, reserved: bool },
    PageFault {
        device: u16,
        addr: u64,
        access: Access,
        present: bool,
        permission: bool,
        reserved: bool,
    },
    DevTabError { device: u16, addr: u64, access: Access, kind: u8 },
    PageTabError { device: u16, addr: u64, access: Access, kind: u8 },
    InvalidRequest { device: u16, addr: u64, translation: bool, kind: u8 },
    Other { code: u8, lo: u64, hi: u64 },
}

/// What an IOMMU's event log reports: an event that the IOMMU logged, or that it dropped events,
/// since the log was full (EventOverflow, MMIO 2020h).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Report {
    Logged(Event),
    Lost,
}

/// An IOMMU's event log, as hv reads it: the frame at physical address `addr`, which hv reaches at
/// `frame`'s address, which only `new` sets, holding `SLOTS` entries of 16 bytes that the IOMMU
/// writes (§2.5), and the entry that hv reads next, which the head pointer register points at, and
/// which only hv moves (MMIO 2010h): only `take` moves the head, past an entry that it read, and
/// `Regs::set_evt_head` writes the register with the head that a log tracks.
pub struct Log {
    frame: Frame,
    addr: u64,
    head: u64,
    /// The entry that `take` read last, and the tail that it had read before it, once it has read
    /// one.
    last: Ghost<Option<(u64, u64)>>,
    /// The entry at the head, its slot and its bits 63:0 and 127:64, once hv has read it, until
    /// `take` moves the head past it.
    held: Ghost<Option<(u64, u64, u64)>>,
    /// The entries that `take` took, in order, each with its slot.
    taken: Ghost<Seq<(u64, u64, u64)>>,
}

impl Log {
    pub closed spec fn spec_addr(&self) -> u64 {
        self.addr
    }

    /// The entry that hv reads next.
    pub closed spec fn spec_head(&self) -> u64 {
        self.head
    }

    /// The entry that hv reads next lies in the log, and an entry that hv holds is that one.
    pub closed spec fn wf(&self) -> bool {
        &&& self.head < SLOTS
        &&& self.held@ matches Some(h) ==> h.0 == self.head
    }

    /// The entry at the head, its slot and its bits 63:0 and 127:64, once hv has read it
    /// (`entry`), until `take` moves the head past it.
    pub closed spec fn spec_held(&self) -> Option<(u64, u64, u64)> {
        self.held@
    }

    /// The entries that `take` took, in order, each with its slot and its bits 63:0 and 127:64.
    pub closed spec fn spec_taken(&self) -> Seq<(u64, u64, u64)> {
        self.taken@
    }

    /// `new` is this log after `take` reported `event`: if it reported one, it's the event in the
    /// entry at the head, which joins the entries that hv took, with its slot, as hv held it if it
    /// held it before, and hv moved the head past it, by one entry; if not, the log is as it was.
    pub open spec fn took(&self, new: Log, event: Option<Event>) -> bool {
        match event {
            Some(e) => {
                let (slot, lo, hi) = new.spec_taken().last();
                &&& new.spec_taken() == self.spec_taken().push((slot, lo, hi))
                &&& slot == self.spec_head()
                &&& self.spec_held() matches Some(h) ==> h == (slot, lo, hi)
                &&& new.spec_held() is None
                &&& e@ == amdvi_event(lo, hi)
                &&& new.spec_addr() == self.spec_addr()
                &&& new.spec_head() == if self.spec_head() + 1 == SLOTS {
                    0
                } else {
                    self.spec_head() + 1
                }
            },
            None => new == *self,
        }
    }

    /// The head is one past the entry that `take` read last, which it read while the tail that it
    /// had read was elsewhere: the head doesn't pass that tail (§2.5).
    pub closed spec fn moved(&self) -> bool {
        &&& self.last@ matches Some((read, tail))
        &&& read < SLOTS && tail < SLOTS && read != tail
        &&& self.head == if read + 1 == SLOTS {
            0
        } else {
            read + 1
        }
    }

    /// The event log in the frame at physical address `addr`, which `va` maps. hv reads it from
    /// its first entry, where writing the log's base register leaves the head pointer (MMIO
    /// 0010h).
    ///
    /// # Safety
    ///
    /// `va` maps the 4 KBytes at `addr`, write-back, for as long as the log is used. The frame is
    /// hv's, and the only writer of it is the IOMMU whose event log base register names it, which
    /// writes it coherently (§2.5). This is the IOMMU's only `Log`. Its head pointer register
    /// points at the log's first entry when hv first reads the log, as a write of the base register
    /// leaves it, and from then on nothing writes the register, or clears it with another write of
    /// the base register, but `Regs::set_evt_head` with this log: otherwise the IOMMU could write an
    /// entry that hv reads. hv writes the base register once, in `start::unit`, before it first
    /// reads the log.
    pub unsafe fn new(va: usize, addr: u64) -> (log: Log)
        ensures
            log.spec_addr() == addr,
            log.wf(),
    {
        // SAFETY: this function's caller vouches that `va` maps the log's frame.
        let frame = unsafe { Frame::new(va) };
        Log {
            frame,
            addr,
            head: 0,
            last: Ghost(None),
            held: Ghost(None),
            taken: Ghost(Seq::empty()),
        }
    }

    pub fn addr(&self) -> (addr: u64)
        ensures
            addr == self.spec_addr(),
    {
        self.addr
    }

    /// The entry that hv reads next.
    pub(crate) fn head(&self) -> (head: u64)
        ensures
            head == self.spec_head(),
    {
        self.head
    }

    /// Reads the entry at the head, bits 63:0 then bits 127:64, with two volatile 8-byte reads,
    /// where `tail` is a tail pointer that hv read before from the IOMMU whose event log base
    /// register names this log (`Regs::evt_tail`), elsewhere: the IOMMU wrote the entry in
    /// full before it moved the tail past it (§2.5), and doesn't write it again until hv has moved
    /// the head past it. The reads, write-back, don't pass hv's earlier read of the tail pointer,
    /// uncached (APM Vol. 2 §7.4.2, Table 7-4's rule a). hv then holds the entry, with its slot,
    /// and an entry that it held reads as it held it.
    #[verifier::external_body]
    fn entry(&mut self, tail: &Tail) -> (r: (u64, u64))
        requires
            old(self).wf(),
            tail.spec_index() < SLOTS,
            old(self).spec_head() != tail.spec_index(),
            tail.spec_log() matches Some(r) && log_base_of(r) == old(self).spec_addr(),
        ensures
            old(self).spec_held() matches Some(h) ==> r == (h.1, h.2),
            *final(self) == (Log { held: Ghost(Some((old(self).head, r.0, r.1))), ..*old(self) }),
    {
        debug_assert_ne!(self.head, tail.index());
        let at = (self.frame.va() + 16 * self.head as usize) as *const u64;
        // SAFETY: `new`'s caller vouches that the address that it gave, `frame`'s, maps the log's 4
        // KBytes, which hold `SLOTS` entries of 16 bytes.
        unsafe { (at.read_volatile(), at.add(1).read_volatile()) }
    }
}

/// The request of the event in the entry whose bits 63:0 are `lo`, where `rw` says whether the
/// event's RW is meaningful for a memory request.
fn access(lo: u64, rw: bool) -> (a: Access)
    ensures
        a@ == amdvi_access(lo, rw),
{
    if lo & (1u64 << 56u64) != 0 {
        Access::Translation
    } else if lo & (1u64 << 51u64) != 0 {
        Access::Interrupt
    } else if rw {
        Access::Memory(Some(lo & (1u64 << 53u64) != 0))
    } else {
        Access::Memory(None)
    }
}

/// The event that the entry whose bits 63:0 are `lo` and bits 127:64 are `hi` reports.
pub fn decode(lo: u64, hi: u64) -> (e: Event)
    ensures
        e@ == amdvi_event(lo, hi),
{
    proof {
        proofs::lemma_fields(lo);
    }
    let code = lo >> 60u64;
    let device = (lo & 0xffff) as u16;
    if code == ILLEGAL_DEV_TABLE_ENTRY {
        Event::IllegalDte {
            device,
            addr: hi,
            access: access(lo, true),
            reserved: lo & (1u64 << 55u64) != 0,
        }
    } else if code == IO_PAGE_FAULT {
        let present = lo & (1u64 << 52u64) != 0;
        Event::PageFault {
            device,
            addr: hi,
            access: access(lo, present),
            present,
            permission: lo & (1u64 << 54u64) != 0,
            reserved: lo & (1u64 << 55u64) != 0,
        }
    } else if code == DEV_TAB_HARDWARE_ERROR {
        Event::DevTabError {
            device,
            addr: hi,
            access: access(lo, true),
            kind: ((lo >> 57u64) & 3) as u8,
        }
    } else if code == PAGE_TAB_HARDWARE_ERROR {
        Event::PageTabError {
            device,
            addr: hi,
            access: access(lo, true),
            kind: ((lo >> 57u64) & 3) as u8,
        }
    } else if code == INVALID_DEVICE_REQUEST && lo & (1u64 << 55u64) == 0 {
        Event::InvalidRequest {
            device,
            addr: hi,
            translation: lo & (1u64 << 56u64) != 0,
            kind: ((lo >> 57u64) & 7) as u8,
        }
    } else {
        Event::Other { code: code as u8, lo, hi }
    }
}

/// Takes what the IOMMU whose registers are `regs` reports through its event log `log` next: the
/// event at the head, if the tail that it reads is elsewhere, after which it moves the head pointer
/// past it; or, once hv has read every event, whether the log overflowed (EventOverflow, MMIO
/// 2020h), in which case it restarts logging (`Regs::restart_events`). It reads EventOverflow
/// before the tail, and the tail's read, uncached, doesn't pass the status register's (APM Vol. 2
/// §7.4.2, Table 7-4's rule f): the IOMMU writes no entry while the bit is set, so if it's set,
/// the tail that hv reads next counts every entry that the IOMMU wrote, and the log restarts only
/// once hv has read them all, even if they arrived between the two reads. A tail beyond the log,
/// which the IOMMU never writes, gives nothing. It takes one event at a time, and a device that
/// keeps faulting keeps the log busy, so callers bound how many they take at a time.
pub fn take<B: Bus>(regs: &mut Regs<B>, log: &mut Log) -> (r: Option<Report>)
    requires
        old(log).wf(),
        old(regs).hw().evt_log matches Some(r) && log_len(r) == SLOTS_LOG && log_base_of(r) == old(
            log,
        ).spec_addr(),
        old(regs).hw().control & IOMMU_EN != 0,
        old(regs).hw().control & EVENT_LOG_EN != 0,
    ensures
        final(regs).hw() == old(regs).hw(),
        final(log).wf(),
        final(log).spec_addr() == old(log).spec_addr(),
        old(log).took(
            *final(log),
            match r {
                Some(Report::Logged(e)) => Some(e),
                _ => None,
            },
        ),
        final(regs).evt_heads() == if r matches Some(Report::Logged(_)) {
            old(regs).evt_heads().push(final(log).spec_head())
        } else {
            old(regs).evt_heads()
        },
{
    let overflowed = regs.status() & EVENT_OVERFLOW != 0;
    let read = regs.evt_tail();
    let tail = read.index();
    if tail >= SLOTS {
        return None;
    }
    if log.head != tail {
        let (lo, hi) = log.entry(&read);
        let next = if log.head + 1 == SLOTS {
            0
        } else {
            log.head + 1
        };
        log.last = Ghost(Some((log.head, tail)));
        log.taken = Ghost(log.taken@.push(log.held@->Some_0));
        log.held = Ghost(None);
        log.head = next;
        regs.set_evt_head(log);
        return Some(Report::Logged(decode(lo, hi)));
    }
    if overflowed {
        regs.restart_events();
        return Some(Report::Lost);
    }
    None
}

/// The line that hv logs for a report, after "AMD-Vi IOMMU <i>: ": an event's name, as Table 42
/// gives it, its address and device, the request, and the reason; any other entry as it is; or
/// that the IOMMU dropped events. Verus has no model of `core::fmt`, so it skips this
/// (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Report {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let request = |access: Access|
            match access {
                Access::Translation => "a translation request",
                Access::Interrupt => "an interrupt request",
                Access::Memory(Some(false)) => "a read",
                Access::Memory(Some(true)) => "a write",
                Access::Memory(None) => "a memory request",
            };
        // The failure that a hardware error's Type names (Table 58); 00b arises only with SNP.
        let failure = |kind: u8|
            ["an error of type 0", "a master abort", "a target abort", "a data error"][kind as usize
                & 3];
        let Report::Logged(event) = *self else {
            return f.write_str("dropped events: its event log was full, and hv restarted it");
        };
        match event {
            Event::IllegalDte { device, addr, access, reserved } => {
                let entry = if reserved {
                    "sets a reserved bit"
                } else {
                    "holds an invalid encoding"
                };
                let access = request(access);
                write!(f, "ILLEGAL_DEV_TABLE_ENTRY at {addr:#x} by {device:#06x}: {access}, its \
                    device table entry {entry}")
            },
            Event::PageFault { device, addr, access, present, permission, reserved } => {
                let cause = match (present, permission, reserved) {
                    (false, _, _) => "not present",
                    (true, true, _) => "without permission",
                    (true, false, true) => "a reserved bit set",
                    (true, false, false) => "an invalid level",
                };
                let access = request(access);
                write!(f, "IO_PAGE_FAULT at {addr:#x} by {device:#06x}: {access}, {cause}")
            },
            Event::DevTabError { device, addr, access, kind } => {
                let (access, failure) = (request(access), failure(kind));
                write!(f, "DEV_TAB_HARDWARE_ERROR by {device:#06x}: {access}, {failure} reading \
                    the device table at {addr:#x}")
            },
            Event::PageTabError { device, addr, access, kind } => {
                let (access, failure) = (request(access), failure(kind));
                write!(f, "PAGE_TAB_HARDWARE_ERROR by {device:#06x}: {access}, {failure} \
                    accessing the page table entry at {addr:#x}")
            },
            Event::InvalidRequest { device, addr, translation, kind } => {
                let access = if translation {
                    "a translation request"
                } else {
                    "a request"
                };
                write!(f, "INVALID_DEVICE_REQUEST at {addr:#x} by {device:#06x}: {access}, type \
                    {kind:#x}")
            },
            Event::Other { code, lo, hi } => {
                write!(f, "event code {code:#x}: {lo:#018x} {hi:#018x}")
            },
        }
    }
}

} // verus!
