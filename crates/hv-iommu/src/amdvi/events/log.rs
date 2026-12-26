// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! An IOMMU's event log, as hv reads it. Its fields are private to this module, so `events::take`
//! can't move the head, or add to the entries that hv took, but through `Log::advance`, which takes
//! only the entry that the trusted `Log::entry` read. Each function here that writes them, `new`,
//! `entry`, and `advance`, states in its contract the value of every field after it, so none of
//! them can change a field otherwise: neither the address that `entry` reads at, nor the entry
//! that hv holds, which only `entry` makes.

use vstd::prelude::*;

use crate::amdvi::unit::{SLOTS, Tail};

#[cfg(verus_only)]
use super::Event;
#[cfg(verus_only)]
use crate::amdvi::regs::spec::log_base_of;
#[cfg(verus_only)]
use hv_hwspec::amdvi::event::amdvi_event;

verus! {

/// An IOMMU's event log, as hv reads it: the frame at physical address `addr`, which hv reaches at
/// `va`, holding `SLOTS` entries of 16 bytes that the IOMMU writes (§2.5), and the entry that hv
/// reads next, which the head pointer register points at, and which only hv moves (MMIO 2010h):
/// only `advance` moves the head, past an entry that `entry` read, and `Regs::set_evt_head`
/// writes the register with the head that a log tracks. Its fields are private to this module, so
/// only `new`, `entry`, and `advance` change them.
pub struct Log {
    va: usize,
    addr: u64,
    head: u64,
    /// The entry that `advance` took last, and the tail, elsewhere, that hv had read before it,
    /// once it has taken one.
    last: Ghost<Option<(u64, u64)>>,
    /// The entry at the head, its slot and its bits 63:0 and 127:64, once hv has read it, until
    /// `advance` moves the head past it.
    held: Ghost<Option<(u64, u64, u64)>>,
    /// The entries that `advance` took, in order, each with its slot.
    taken: Ghost<Seq<(u64, u64, u64)>>,
}

impl Log {
    pub closed spec fn spec_addr(&self) -> u64 {
        self.addr
    }

    /// The virtual address at which hv reads the log, which only `new` sets.
    pub closed spec fn spec_va(&self) -> usize {
        self.va
    }

    /// The entry that `advance` took last, and the tail that hv had read before it.
    pub closed spec fn spec_last(&self) -> Option<(u64, u64)> {
        self.last@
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
    /// (`entry`), until `advance` moves the head past it.
    pub closed spec fn spec_held(&self) -> Option<(u64, u64, u64)> {
        self.held@
    }

    /// The entries that `advance` took, in order, each with its slot and its bits 63:0 and 127:64.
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

    /// The head is one past the entry that `advance` took last, which hv read while a tail that it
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
            log.spec_va() == va,
            log.spec_head() == 0,
            log.spec_last() is None,
            log.spec_held() is None,
            log.spec_taken() == Seq::<(u64, u64, u64)>::empty(),
            log.wf(),
    {
        Log { va, addr, head: 0, last: Ghost(None), held: Ghost(None), taken: Ghost(Seq::empty()) }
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
    pub(super) fn entry(&mut self, tail: &Tail) -> (r: (u64, u64))
        requires
            old(self).wf(),
            tail.spec_index() < SLOTS,
            old(self).spec_head() != tail.spec_index(),
            tail.spec_log() matches Some(r) && log_base_of(r) == old(self).spec_addr(),
        ensures
            old(self).spec_held() matches Some(h) ==> h == (old(self).spec_head(), r.0, r.1),
            final(self).spec_held() == Some((old(self).spec_head(), r.0, r.1)),
            final(self).spec_va() == old(self).spec_va(),
            final(self).spec_addr() == old(self).spec_addr(),
            final(self).spec_head() == old(self).spec_head(),
            final(self).spec_last() == old(self).spec_last(),
            final(self).spec_taken() == old(self).spec_taken(),
            final(self).wf(),
    {
        debug_assert_ne!(self.head, tail.index());
        let at = (self.va + 16 * self.head as usize) as *const u64;
        // SAFETY: `new`'s caller vouches that `va` maps the log's 4 KBytes, which hold `SLOTS`
        // entries of 16 bytes.
        unsafe { (at.read_volatile(), at.add(1).read_volatile()) }
    }

    /// Takes the entry that hv holds, which `entry` read at the head, where `tail` is a tail
    /// pointer that hv read before from the IOMMU whose event log base register names this log,
    /// elsewhere: it joins the entries that hv took, with its slot, and the head moves past it, by
    /// one entry. It reads nothing, and it changes no other field.
    pub(super) fn advance(&mut self, tail: &Tail)
        requires
            old(self).wf(),
            old(self).spec_held() is Some,
            tail.spec_index() < SLOTS,
            old(self).spec_head() != tail.spec_index(),
            tail.spec_log() matches Some(b) && log_base_of(b) == old(self).spec_addr(),
        ensures
            final(self).spec_taken() == old(self).spec_taken().push(old(self).spec_held()->Some_0),
            final(self).spec_held() is None,
            final(self).spec_last() == Some((old(self).spec_head(), tail.spec_index())),
            final(self).spec_va() == old(self).spec_va(),
            final(self).spec_addr() == old(self).spec_addr(),
            final(self).spec_head() == if old(self).spec_head() + 1 == SLOTS {
                0
            } else {
                old(self).spec_head() + 1
            },
            final(self).wf(),
            final(self).moved(),
    {
        let _ = tail;
        let ghost t = tail.spec_index();
        let next = if self.head + 1 == SLOTS {
            0
        } else {
            self.head + 1
        };
        self.last = Ghost(Some((self.head, t)));
        self.taken = Ghost(self.taken@.push(self.held@->Some_0));
        self.held = Ghost(None);
        self.head = next;
    }
}

} // verus!
