// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The APIC bus that a dispatch checked, for its run (`HeldBus`), in a module of its own, so that
//! only `HeldBus::new`, which takes the claim on the bus's slot, builds one, and nothing but its
//! methods reads the bus.

use vstd::prelude::*;
use vstd::rwlock::RwLock;

use hv_abi_verus::vp::WakeSet;
#[cfg(verus_keep_ghost)]
use hv_hwspec::lapic::cr8_from_tpr;
use hv_shootdown::partition::Kick;
use hv_spec::prim::VpRef;
use hv_spec::state::Event;
use hv_virt::event::{Injection, Interruptibility};

#[cfg(verus_keep_ghost)]
use super::calls::Call;
use super::calls::Calls;
use super::{ApicBus, Events};
#[cfg(verus_keep_ghost)]
use crate::apic::access::spec::applies;
use crate::apic::access::{Access, Outcome};
#[cfg(verus_keep_ghost)]
use crate::apic::halt::spec::holds;
use crate::apic::halt::{Halt, Waiting};
use crate::apic::history::LocalHistory;
use crate::apic::plan::Taken;
#[cfg(verus_keep_ghost)]
use crate::apic::plan::spec::{accepts_pic, plans, tied_view, vlapic_regs_wf};
#[cfg(verus_keep_ghost)]
use crate::apic::shut::spec::unhalted;
use crate::apic::timer::Now;
#[cfg(verus_keep_ghost)]
use crate::apic::timer::spec::reports as reports_deadline;
#[cfg(verus_keep_ghost)]
use crate::apic::untake::spec::{takes_back, untakes};
use crate::apic::{LocalCell, LocalPred, plan, send};
#[cfg(verus_only)]
use crate::apic::{from_child, latched};
use crate::directory::events::Entry;
use crate::directory::events::protocol::EventProtocol;
#[cfg(verus_keep_ghost)]
use crate::directory::events::protocol::Seal;
#[cfg(verus_keep_ghost)]
use crate::directory::events::spec::{
    covers, gave, has, reports, shows, standing, took, vector_of,
};
use crate::directory::ipi::Trace;
#[cfg(verus_keep_ghost)]
use crate::directory::ipi::spec::reported;
use crate::directory::slot::Claim;
use crate::directory::{Records, VP_WORDS};
#[cfg(verus_keep_ghost)]
use crate::switch::spec::apic_msr as spec_apic_msr;

verus! {

/// The witness of a look that found no stale mark on a held bus's VP (`HeldBus::is_stale`), which
/// the run's log takes (`Calls::unmarked`). Its field is private, so only that look makes one.
// Only ghost code makes one, and plain builds erase ghost code.
#[allow(dead_code)]
pub tracked struct NoMark {
    ghost private: (),
}

/// A write that a dispatch or its run made of the held slot (#3292): of a stage A VP's event words,
/// with the event that it wrote, an NMI or an external interrupt, and the entries of the words'
/// history that it found and left; of a stage B VP's APIC side, with the entries of the side's
/// history that its hold found and left; or a send of the VP's ICR. The entries alone don't fix a
/// stage A event: a take of one that the words lacked, or a give of one that they had, leaves them
/// as it found them.
pub enum Write {
    /// The take of an event that hv injects (`HeldBus::take`).
    Take(Injection, Entry, Entry),
    /// The give of an event (`HeldBus::give`).
    Give(Injection, Entry, Entry),
    /// A hold of the APIC side that wrote it (`HeldBus::plan_take`, `untake`, `apply`, `hold`,
    /// `unhalt`).
    Side(LocalHistory::history, LocalHistory::history),
    /// The send of a completed ICR, an x2APIC one if `true` and an xAPIC one otherwise
    /// (`HeldBus::send_ipi`).
    Send(u64, bool),
}

/// The writes that a dispatch made of its stage A VP's slot's event words before its run
/// (`dispatch::take_injection`): the give of the VMM's event `event`, with the entries that the
/// write found and left, `given`, if it gave one.
pub open spec fn given_writes(event: Option<Injection>, given: Option<(Entry, Entry)>) -> Seq<
    Write,
> {
    match given {
        Some(g) => Seq::<Write>::empty().push(Write::Give(event->Some_0, g.0, g.1)),
        None => Seq::empty(),
    }
}

/// The writes of the held slot (`Write`), in their order (`made`). Its field is private, and
/// only `HeldBus::new` makes one, empty, with the `Last` of the dispatch that holds the slot, so
/// only `HeldBus`'s writes add to it, and a run, which never has the `ApicBus` that `HeldBus::new`
/// takes, can't drop what it wrote (`super::run`).
pub tracked struct Writes {
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    ghost made: Seq<Write>,
}

impl Writes {
    /// The writes.
    pub closed spec fn made(self) -> Seq<Write> {
        self.made
    }
}

/// What a dispatch and its run hold of the held slot between their holds of it (`HeldBus::of_side`):
/// the last entry of the history of the slot's APIC side that a hold of the side found or wrote,
/// if any (`side`), the seal of the slot's event words (`words`), which the dispatch took from
/// its claim, unsealed (`Slot::take_unsealed`), for the reads and writes of the words
/// (`HeldBus::snapshot`, `take`, `give`), and puts back before it parks the VP, and the writes of
/// the slot that were made with it (`writes`). The run passes them on as one value.
pub tracked struct Last {
    pub side: Option<LocalHistory::history>,
    pub words: EventProtocol::seal,
    pub writes: Writes,
}

/// The APIC bus of a dispatch that holds the bus's slot (`ApicBus::holds`) and checked the bus well
/// formed (`ApicBus::wf`), for the holds of the VP's APIC side and the ICR sends of the dispatch
/// and of the run that it starts. They take from it only the held slot's side, in holds that write
/// it with the seal that the dispatch took from its claim, unsealed, each of which `Last`'s writes
/// take (`plan_take`, `untake`, `apply`, `hold`, `unhalt`), or that only read it (`apply`, `cr8`,
/// `deadline`), the slot's event words (`snapshot`, `take`, `give`), the VP's index (`vp`) and its
/// partition (`partition`), its stale mark (`take_stale`, `is_stale`), its remote TLB flushes
/// (`flush`, `finish_flush`), and sends within the bus's partition (`send_ipi`), with no proof of
/// their own that it's well formed, and never the bus itself, whose fields are private, nor the
/// side's lock or seal: so verified code can't point them at another slot's side, or another
/// partition, nor write the side, or send, unseen by `Last`. It borrows the claim's seal, the
/// side's only one, rather than the claim, from which the dispatch takes the VP's record for the
/// run, so the one that `dispatch` builds can't outlive the claim. The slot parks the VP only with
/// the seal back in the claim (`Slot::park`), and parking one shut without it needs the side's mark
/// (`Slot::park_shut`), which `dispatch` never gets: `Slot::create` gives it to its caller, and its
/// only production caller is the VP port's CreateVp.
pub struct HeldBus<'b, 'a, R, M: Records<R>, K: Kick> {
    bus: &'b ApicBus<'a, R, M, K>,
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    seal: Tracked<&'b LocalHistory::sealed>,
}

impl<'b, 'a, R, M: Records<R>, K: Kick> HeldBus<'b, 'a, R, M, K> {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.bus.wf()
        &&& self.seal@.instance_id() == self.bus.directory().history_id(
            self.bus.partition() as nat,
            self.bus.vp() as nat,
        )
        &&& !self.seal@.value()
    }

    /// The bus.
    pub closed spec fn view(self) -> ApicBus<'a, R, M, K> {
        *self.bus
    }

    /// The protocol instance of the held slot's event words.
    pub open spec fn events_id(self) -> vstd::tokens::InstanceId {
        self@.directory().events_id(self@.partition() as nat, self@.vp() as nat)
    }

    /// `l` is of the held slot: its entry, if any, is of the history of the slot's APIC side
    /// (`local`'s), one that a hold of the side by the dispatch, or by its run, found or wrote; and
    /// its seal is the one of the slot's event words, unsealed.
    pub open spec fn of_side(self, l: Last) -> bool {
        &&& l.side matches Some(x) ==> x.instance_id() == self@.directory().history_id(
            self@.partition() as nat,
            self@.vp() as nat,
        )
        &&& l.words.instance_id() == self.events_id()
        &&& l.words.value() is Open
    }

    /// Bus `bus`, which is well formed, for the dispatch that holds its slot, with claim `claim`,
    /// and the seals of the slot's APIC side and of its event words, `words`, unsealed, which the
    /// dispatch took from the claim, with what the dispatch holds of the slot before it holds the
    /// side or writes the words: no entry of the side, `words`, and no writes yet (`Last`). Only
    /// here does a `Last` start, so the run, which has the bus's `HeldBus` but never its `ApicBus`,
    /// can't start another with no writes.
    pub fn new(
        bus: &'b ApicBus<'a, R, M, K>,
        Ghost(claim): Ghost<Claim<R, M>>,
        seal: Tracked<&'b LocalHistory::sealed>,
        Tracked(words): Tracked<EventProtocol::seal>,
    ) -> (r: (Self, Tracked<Last>))
        requires
            bus.wf(),
            bus.holds(claim),
            seal@.instance_id() == bus.directory().history_id(
                bus.partition() as nat,
                bus.vp() as nat,
            ),
            !seal@.value(),
        ensures
            r.0@ == *bus,
            r.1@.side is None,
            r.1@.words == words,
            r.1@.writes.made() == Seq::<Write>::empty(),
    {
        (
            HeldBus { bus, seal },
            Tracked(Last { side: None, words, writes: Writes { made: Seq::empty() } }),
        )
    }

    /// The instance of the history of the held slot's APIC side.
    pub open spec fn side_id(self) -> vstd::tokens::InstanceId {
        self@.directory().history_id(self@.partition() as nat, self@.vp() as nat)
    }

    /// The APIC side of the held slot, the bus's VP's, its history, and the seal of the side,
    /// unsealed, for the holds below, which alone write it.
    fn side(&self) -> (r: (
        &'a RwLock<LocalCell, LocalPred>,
        Tracked<&'a LocalHistory::Instance>,
        Tracked<&'b LocalHistory::sealed>,
    ))
        ensures
            r.0.pred().inst == r.1@.id(),
            r.1@.id() == self.side_id(),
            r.2@.instance_id() == self.side_id(),
            !r.2@.value(),
    {
        proof {
            use_type_invariant(self);
        }
        let (lock, instance) = self.bus.local();
        (lock, instance, self.seal)
    }

    /// Plans the next entry of the bus's VP, a stage B one, and takes what the plan injects fresh,
    /// in one hold of its APIC side (`apic::plan::plan_take`), and returns the VP that the side's
    /// slot holds, from which the timer's expiry pends its events. A plan, which writes the side,
    /// goes into `last`'s writes (`Write::Side`), with the entries that its hold found and left;
    /// `None`, for a side that the hold leaves as it is, adds none.
    // Plain builds erase `last`, which only ghost code reads; the plan needs each of its inputs.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    #[allow(clippy::too_many_arguments)]
    pub fn plan_take(
        &self,
        redo: Option<Injection>,
        state: Interruptibility,
        debug: bool,
        pic: Option<u8>,
        now: Option<Now>,
        last: &mut Tracked<Last>,
    ) -> (r: (Option<Taken>, Tracked<plan::Entries>, Ghost<VpRef>))
        requires
            self.of_side(old(last)@),
        ensures
            self.of_side(final(last)@),
            final(last)@.side == Some(r.1@.2),
            final(last)@.words == old(last)@.words,
            r.0 is None ==> final(last)@.writes.made() == old(last)@.writes.made(),
            r.0 is Some ==> final(last)@.writes.made() == old(last)@.writes.made().push(
                Write::Side(r.1@.0, r.1@.2),
            ),
            r.1@.0.instance_id() == self.side_id(),
            r.1@.1.instance_id() == self.side_id(),
            r.1@.2.instance_id() == self.side_id(),
            r.1@.1.key() == r.1@.0.key() || r.1@.1.key() == r.1@.0.key() + 1,
            r.1@.2.key() == r.1@.1.key() + 1,
            r.0 is None ==> {
                &&& r.1@.1 == r.1@.0
                &&& r.1@.2.value() == r.1@.0.value()
                &&& r.1@.0.value() matches Some(v) ==> !(v.activity is Active) || latched(v.events)
            },
            r.0 matches Some(t) ==> {
                &&& r.1@.0.value() is Some
                &&& r.1@.1.value() is Some
                &&& r.1@.2.value() is Some
                &&& plans(
                    r.1@.0.value()->Some_0,
                    r.1@.1.value()->Some_0,
                    r.1@.2.value()->Some_0,
                    r.1@.1.key() == r.1@.0.key(),
                    r.2@,
                    redo,
                    state,
                    debug,
                    pic,
                    now,
                    t.plan,
                    t.pic,
                )
                &&& t.accepts == accepts_pic(r.1@.1.value()->Some_0)
                &&& now matches Some(now) ==> reports_deadline(
                    r.1@.2.value()->Some_0,
                    now,
                    t.deadline,
                )
                &&& vlapic_regs_wf(r.1@.0.value()->Some_0)
                &&& vlapic_regs_wf(r.1@.1.value()->Some_0)
            },
    {
        let (lock, instance, seal) = self.side();
        let ghost vp = lock.pred().vp;
        let (r, Tracked(entries)) = plan::plan_take(
            lock,
            instance,
            seal,
            Ghost(vp),
            redo,
            state,
            debug,
            pic,
            now,
        );
        proof {
            let tracked l = last.borrow_mut();
            l.side = Some(entries.2);
            if r is Some {
                l.writes.made = l.writes.made.push(Write::Side(entries.0, entries.2));
            }
        }
        (r, Tracked(entries), Ghost(vp))
    }

    /// Takes back injection `i`, an NMI or an external interrupt that the VMM's event `e` stands
    /// for, into the APIC side of the bus's VP, a stage B one, in one hold (`apic::untake::untake`),
    /// and returns the VP that the side's slot holds. The hold goes into `last`'s writes
    /// (`Write::Side`), with the entries that it found and left.
    // Plain builds erase `e` and `last`, which only ghost code reads.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn untake(&self, Ghost(e): Ghost<Event>, i: Injection, last: &mut Tracked<Last>) -> (r: (
        Tracked<send::Entries>,
        Ghost<VpRef>,
    ))
        requires
            takes_back(i, e),
            e.source is Vmm,
            self.of_side(old(last)@),
        ensures
            self.of_side(final(last)@),
            final(last)@.side == Some(r.0@.1),
            final(last)@.words == old(last)@.words,
            final(last)@.writes.made() == old(last)@.writes.made().push(
                Write::Side(r.0@.0, r.0@.1),
            ),
            r.0@.0.instance_id() == self.side_id(),
            r.0@.1.instance_id() == self.side_id(),
            r.0@.1.key() == r.0@.0.key() + 1,
            r.0@.0.value() is None <==> r.0@.1.value() is None,
            r.0@.0.value() is Some ==> r.0@.1.value()->Some_0 == untakes(r.0@.0.value()->Some_0, e),
            r.0@.0.value() matches Some(f) ==> tied_view(f) && vlapic_regs_wf(f),
    {
        let (lock, instance, seal) = self.side();
        let ghost vp = lock.pred().vp;
        let Tracked(entries) = crate::apic::untake::untake(lock, instance, seal, Ghost(e), i);
        proof {
            let tracked l = last.borrow_mut();
            l.side = Some(entries.1);
            l.writes.made = l.writes.made.push(Write::Side(entries.0, entries.1));
        }
        (Tracked(entries), Ghost(vp))
    }

    /// Serves the access `access` of the bus's VP, a stage B one, from its APIC side
    /// (`apic::access::apply`), and returns the VP that the side's slot holds. A write that the
    /// vLAPIC takes goes into `last`'s writes (`Write::Side`), with the entries that its hold found
    /// and left; any other outcome, whose hold writes nothing, adds none.
    // Plain builds erase `last`, which only ghost code reads.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn apply(
        &self,
        access: Access,
        operand: u64,
        width: u64,
        tsc: u64,
        last: &mut Tracked<Last>,
    ) -> (r: (Outcome, Tracked<send::Entries>, Ghost<VpRef>))
        requires
            width < 64,
            access matches Access::Read(msr) ==> spec_apic_msr(msr),
            access matches Access::Write(msr) ==> spec_apic_msr(msr),
            self.of_side(old(last)@),
        ensures
            self.of_side(final(last)@),
            final(last)@.side == Some(r.1@.1),
            final(last)@.words == old(last)@.words,
            r.0 is Written ==> final(last)@.writes.made() == old(last)@.writes.made().push(
                Write::Side(r.1@.0, r.1@.1),
            ),
            !(r.0 is Written) ==> final(last)@.writes.made() == old(last)@.writes.made(),
            r.1@.0.instance_id() == self.side_id(),
            r.1@.1.instance_id() == self.side_id(),
            r.0 is Gone <==> r.1@.0.value() is None,
            r.1@.0.value() is None <==> r.1@.1.value() is None,
            r.0 is Written ==> r.1@.1.key() == r.1@.0.key() + 1,
            !(r.0 is Written) ==> r.1@.1 == r.1@.0,
            access is Read || access is Cr8Read || access is PageRead ==> r.1@.1 == r.1@.0,
            access is PageRead || access is PageWrite ==> !(r.0 is Fault),
            r.1@.0.value() is Some ==> applies(
                r.1@.0.value()->Some_0,
                r.1@.1.value()->Some_0,
                r.2@,
                access,
                operand,
                width,
                tsc,
                r.0,
            ),
    {
        let (lock, instance, seal) = self.side();
        let ghost vp = lock.pred().vp;
        let (o, Tracked(entries)) = crate::apic::access::apply(
            lock,
            instance,
            seal,
            Ghost(vp),
            access,
            operand,
            width,
            tsc,
        );
        proof {
            let tracked l = last.borrow_mut();
            l.side = Some(entries.1);
            if o is Written {
                l.writes.made = l.writes.made.push(Write::Side(entries.0, entries.1));
            }
        }
        (o, Tracked(entries), Ghost(vp))
    }

    /// Decides what hv does with the bus's VP, a stage B one, at its HLT or as its APIC side says,
    /// in one hold of the side (`apic::halt::hold`). The hold goes into `last`'s writes
    /// (`Write::Side`), with the entries that it found and left.
    // Plain builds erase `last`, which only ghost code reads; the decision needs each of its inputs.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    #[allow(clippy::too_many_arguments)]
    pub fn hold(
        &self,
        nmi: bool,
        halting: bool,
        w: Waiting,
        pic: Option<u8>,
        now: Now,
        last: &mut Tracked<Last>,
    ) -> (r: (Option<Option<Halt>>, Tracked<plan::Entries>, Ghost<VpRef>))
        requires
            self.of_side(old(last)@),
        ensures
            self.of_side(final(last)@),
            final(last)@.side == Some(r.1@.2),
            final(last)@.words == old(last)@.words,
            final(last)@.writes.made() == old(last)@.writes.made().push(
                Write::Side(r.1@.0, r.1@.2),
            ),
            r.1@.0.instance_id() == self.side_id(),
            r.1@.1.instance_id() == self.side_id(),
            r.1@.2.instance_id() == self.side_id(),
            r.1@.1.key() == r.1@.0.key() || r.1@.1.key() == r.1@.0.key() + 1,
            r.1@.2.key() == r.1@.1.key() + 1,
            r.0 is None ==> r.1@.0.value() is None && r.1@.1 == r.1@.0 && r.1@.2.value() is None,
            r.0 matches Some(d) ==> {
                &&& r.1@.0.value() is Some
                &&& r.1@.1.value() is Some
                &&& r.1@.2.value() is Some
                &&& holds(
                    r.1@.0.value()->Some_0,
                    r.1@.1.value()->Some_0,
                    r.1@.2.value()->Some_0,
                    r.1@.1.key() == r.1@.0.key(),
                    r.2@,
                    nmi,
                    halting,
                    w,
                    pic,
                    now,
                    d,
                )
            },
    {
        let (lock, instance, seal) = self.side();
        let ghost vp = lock.pred().vp;
        let (r, Tracked(entries)) = crate::apic::halt::hold(
            lock,
            instance,
            seal,
            Ghost(vp),
            nmi,
            halting,
            w,
            pic,
            now,
        );
        proof {
            let tracked l = last.borrow_mut();
            l.side = Some(entries.2);
            l.writes.made = l.writes.made.push(Write::Side(entries.0, entries.2));
        }
        (r, Tracked(entries), Ghost(vp))
    }

    /// Makes the bus's VP, a stage B one, active again if its APIC side says that it's halted, in
    /// one hold of the side (`apic::shut::unhalt`). The hold goes into `last`'s writes
    /// (`Write::Side`), with the entries that it found and left.
    // Plain builds erase `last`, which only ghost code reads.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn unhalt(&self, last: &mut Tracked<Last>) -> (r: Tracked<send::Entries>)
        requires
            self.of_side(old(last)@),
        ensures
            self.of_side(final(last)@),
            final(last)@.side == Some(r@.1),
            final(last)@.words == old(last)@.words,
            final(last)@.writes.made() == old(last)@.writes.made().push(Write::Side(r@.0, r@.1)),
            r@.0.instance_id() == self.side_id(),
            r@.1.instance_id() == self.side_id(),
            r@.1.key() == r@.0.key() + 1,
            r@.0.value() is None <==> r@.1.value() is None,
            r@.0.value() is Some ==> r@.1.value()->Some_0 == unhalted(r@.0.value()->Some_0),
    {
        let (lock, instance, seal) = self.side();
        let Tracked(entries) = crate::apic::shut::unhalt(lock, instance, seal);
        proof {
            let tracked l = last.borrow_mut();
            l.side = Some(entries.1);
            l.writes.made = l.writes.made.push(Write::Side(entries.0, entries.1));
        }
        Tracked(entries)
    }

    /// The CR8 class of the bus's VP's APIC side, read in one hold that only reads
    /// (`apic::regs::cr8`), with the history's entry for the side that it read, no earlier than the
    /// last one that `last` holds, if any.
    // Plain builds erase `last`, which only ghost code reads.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn cr8(&self, Tracked(last): Tracked<&Last>) -> (r: (
        Option<u8>,
        Tracked<LocalHistory::history>,
    ))
        requires
            self.of_side(*last),
        ensures
            r.1@.instance_id() == self.side_id(),
            last.side matches Some(e) ==> e.key() <= r.1@.key(),
            r.0 is None <==> r.1@.value() is None,
            r.0 matches Some(c) ==> c < 16 && c as u64 == cr8_from_tpr(
                r.1@.value()->Some_0.apic.ints.tpr,
            ),
    {
        let (lock, instance, _) = self.side();
        crate::apic::regs::cr8(lock, instance, Tracked(&last.side))
    }

    /// The run page's deadline for the timer of the bus's VP's APIC side at `now`, read in one hold
    /// that only reads (`apic::timer::deadline`), or 0 for a slot that holds no side.
    pub fn deadline(&self, now: Now) -> u64 {
        let (lock, _, _) = self.side();
        crate::apic::timer::deadline(lock, now)
    }

    /// The events asserted for the bus's VP, read with the seal of its slot's event words that
    /// `last` holds, and the history's entry for the time they were so, with every event of an
    /// earlier entry, `prev`, from which no write cleared bits (`Slot::snapshot`).
    // Plain builds erase `last`, which only ghost code reads.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn snapshot(&self, prev: Tracked<Option<Entry>>, last: &Tracked<Last>) -> (r: (
        Events,
        Tracked<Entry>,
    ))
        requires
            prev@ matches Some(p) ==> p.instance_id() == self.events_id(),
            self.of_side(last@),
        ensures
            r.1@.instance_id() == self.events_id(),
            standing(r.1@.value()),
            r.1@.value().clears == last@.words.value()->clears,
            reports(r.1@.value().words, r.0.nmi, r.0.interrupt),
            shows(r.1@.value(), r.0.nmi, r.0.interrupt),
            prev@ matches Some(p) ==> standing(p.value()) && p.value().clears
                == last@.words.value()->clears ==> p.value().events.subset_of(r.1@.value().events),
    {
        proof {
            use_type_invariant(self);
        }
        self.bus.slot().0.snapshot(prev, Tracked(&last.borrow().words))
    }

    /// A second look at the events asserted for the bus's VP, after `prev`, the entry that a take
    /// left, with the seal that `last` holds, and the entry for its last read (`Slot::reread`).
    // Plain builds erase `last`, which only ghost code reads.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn reread(&self, prev: Tracked<Entry>, last: &Tracked<Last>) -> (r: (
        Events,
        Tracked<Entry>,
    ))
        requires
            prev@.instance_id() == self.events_id(),
            self.of_side(last@),
        ensures
            r.1@.instance_id() == self.events_id(),
            standing(r.1@.value()),
            r.1@.value().clears == last@.words.value()->clears,
            has(r.1@.value(), r.0.nmi, r.0.interrupt),
            standing(prev@.value()) && prev@.value().clears == last@.words.value()->clears
                ==> covers(prev@.value(), r.0.nmi, r.0.interrupt) && prev@.value().events.subset_of(
                r.1@.value().events,
            ),
    {
        proof {
            use_type_invariant(self);
        }
        self.bus.slot().0.reread(prev, Tracked(&last.borrow().words))
    }

    /// Takes `e`, an NMI or an external interrupt, from the bus's VP's events, with the seal that
    /// `last` holds, after `planned`, the entry that `snapshot` returned (`Slot::take`). Returns the
    /// entries that it found and left, which `last`'s writes take (`Write::Take`).
    // Plain builds erase `last`, which only ghost code reads.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn take(&self, e: Injection, planned: Tracked<Entry>, last: &mut Tracked<Last>) -> (r:
        Tracked<(Entry, Entry)>)
        requires
            e is Nmi || e is Interrupt,
            planned@.instance_id() == self.events_id(),
            standing(planned@.value()),
            self.of_side(old(last)@),
        ensures
            self.of_side(final(last)@),
            final(last)@.side == old(last)@.side,
            final(last)@.words.value() == (Seal::Open {
                clears: old(last)@.words.value()->clears + 1,
            }),
            final(last)@.writes.made() == old(last)@.writes.made().push(Write::Take(e, r@.0, r@.1)),
            r@.0.instance_id() == self.events_id(),
            took(r@.0, r@.1, vector_of(e)),
            r@.1.value().clears == final(last)@.words.value()->clears,
            planned@.value().clears == old(last)@.words.value()->clears
                ==> planned@.value().events.subset_of(r@.0.value().events),
    {
        proof {
            use_type_invariant(self);
        }
        let r = self.bus.slot().0.take(e, planned, Tracked(&mut last.borrow_mut().words));
        proof {
            let tracked l = last.borrow_mut();
            l.writes.made = l.writes.made.push(Write::Take(e, r@.0, r@.1));
        }
        r
    }

    /// Asserts `e`, an NMI or an external interrupt, for the bus's VP, with the seal that `last`
    /// holds (`Slot::give`). Returns the entries that it found, with every event of an earlier
    /// entry, `prev`, if any, from which no write cleared bits, and left, which `last`'s writes
    /// take (`Write::Give`).
    // Plain builds erase `last`, which only ghost code reads.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn give(&self, e: Injection, prev: Tracked<Option<Entry>>, last: &mut Tracked<Last>) -> (r:
        Tracked<(Entry, Entry)>)
        requires
            e is Nmi || e is Interrupt,
            prev@ matches Some(p) ==> p.instance_id() == self.events_id(),
            self.of_side(old(last)@),
        ensures
            self.of_side(final(last)@),
            final(last)@.side == old(last)@.side,
            final(last)@.words == old(last)@.words,
            final(last)@.writes.made() == old(last)@.writes.made().push(Write::Give(e, r@.0, r@.1)),
            r@.0.instance_id() == self.events_id(),
            gave(r@.0, r@.1, vector_of(e)),
            r@.1.value().clears == final(last)@.words.value()->clears,
            prev@ matches Some(p) ==> standing(p.value()) && p.value().clears == old(
                last,
            )@.words.value()->clears ==> p.value().events.subset_of(r@.0.value().events),
    {
        proof {
            use_type_invariant(self);
        }
        let r = self.bus.slot().0.give(e, prev, Tracked(&last.borrow().words));
        proof {
            let tracked l = last.borrow_mut();
            l.writes.made = l.writes.made.push(Write::Give(e, r@.0, r@.1));
        }
        r
    }

    /// The bus's VP's index in its partition.
    pub fn vp(&self) -> (r: u8)
        ensures
            r == self@.vp(),
    {
        self.bus.index()
    }

    /// The bus's partition, for the check before each of the VP's entries (`child::Host::refresh`).
    pub fn partition(&self) -> (r: u64)
        ensures
            r == self@.partition(),
    {
        self.bus.child()
    }

    /// Reads and clears the bus's VP's stale mark (`Directory::take_stale`): true if a remote TLB
    /// flush marked it since its last take.
    pub fn take_stale(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        self.bus.take_stale()
    }

    /// Whether the bus's VP has a stale mark (`Directory::is_stale`), which stays. A look that finds
    /// none adds itself to the run's log, `calls`.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn is_stale(&self, calls: &mut Tracked<Calls>) -> (r: bool)
        ensures
            final(calls)@.made() == if r {
                old(calls)@.made()
            } else {
                old(calls)@.made().push(Call::Unmarked)
            },
    {
        proof {
            use_type_invariant(self);
        }
        let r = self.bus.is_stale();
        if !r {
            proof {
                calls.borrow_mut().unmarked(NoMark { private: () });
            }
        }
        r
    }

    /// Flushes the VPs of `targets` in the bus's partition, for the bus's VP (`Directory::flush`):
    /// marks them stale, and kicks each other target that another CPU runs out of that run. The
    /// VP ends its flush with `finish_flush`.
    pub fn flush(&self, targets: &[u64; VP_WORDS]) {
        proof {
            use_type_invariant(self);
        }
        self.bus.flush(targets)
    }

    /// Ends the bus's VP's flush (`Directory::finish_flush`): true if the VP drops its
    /// translations before it resumes.
    pub fn finish_flush(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        self.bus.finish_flush()
    }

    /// Sends `icr`, a completed ICR of the bus's VP, of its x2APIC interface if `x2apic` and of its
    /// xAPIC page otherwise, to the VPs of the bus's partition (`Directory::send_ipi`): the
    /// receivers that it woke, if any, and the send's trace. The send goes into `last`'s writes
    /// (`Write::Send`), and `last` takes the last entry of the VP's side that the send's holds found
    /// or wrote, if it held the side: the scan reads every VP's, and a delivery that names the
    /// sender writes its own.
    // Plain builds erase `last`, which only ghost code reads.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn send_ipi(&self, icr: u64, x2apic: bool, last: &mut Tracked<Last>) -> (r: (
        Option<WakeSet>,
        Ghost<Trace>,
    ))
        requires
            self.of_side(old(last)@),
        ensures
            self@.directory().sent(self@.partition(), self@.vp(), icr, x2apic, reported(r.0), r.1@),
            r.0 is Some <==> reported(r.0).contains(true),
            self.of_side(final(last)@),
            final(last)@.words == old(last)@.words,
            final(last)@.writes.made() == old(last)@.writes.made().push(Write::Send(icr, x2apic)),
    {
        proof {
            use_type_invariant(self);
        }
        let (wake, trace, Tracked(own)) = self.bus.send_ipi(icr, x2apic);
        proof {
            let tracked l = last.borrow_mut();
            if own is Some {
                l.side = own;
            }
            l.writes.made = l.writes.made.push(Write::Send(icr, x2apic));
        }
        (wake, trace)
    }
}

} // verus!
