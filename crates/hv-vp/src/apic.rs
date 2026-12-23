// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's APIC side (docs/architecture/vlapic.md): its vLAPIC, its timer's count and clock,
//! its pending NMI, its latched INIT and SIPI, and its activity. CreateVp puts it in the VP's record,
//! which only the port's calls reach in setup, through the record's claim (`record::Record::side`),
//! and FinalizePartition moves it into the VP's slot of the directory, behind the slot's lock
//! (`directory::slot::Slot::local`), before it parks the record, so that every CPU that delivers to
//! the VP reaches it: the VP's own dispatches, the IPIs of its partition's other VPs, and its VMM's
//! interrupts. So a VMM's interrupt for a stage B VP belongs in the record's side before
//! FinalizePartition, under the port's claim, and in the lock's after it (`Slot::deliver`). The
//! lock holds none for an empty slot, a stage A VP, or a VP whose partition is in setup, and
//! DeleteVp takes the side away, so that a sender that comes later finds no VP. The directory never
//! frees a slot, so the lock outlives every sender that reaches it.
//!
//! The lock's rules, which DispatchVp and the kicks rely on:
//! - No CPU takes it in NMI context, since a kick's NMI can land on a CPU that holds it.
//! - No CPU holds it across a VM entry. DispatchVp names its CPU in the slot's word
//!   (`directory::slot::Slot::run`) before it plans, plans and takes under the lock, releases it,
//!   and then enters through its CPU's entry gate. A sender writes under the lock, releases it, and
//!   only then reads the slot's word (`Slot::deliver`), then closes the gate of the CPU that the
//!   word names and kicks that CPU. So a write that a plan missed comes after the plan's hold, and
//!   its sender finds the dispatch's CPU in the word: the closed gate holds the entry back, or the
//!   kick's NMI ends the run in the guest, and the next dispatch plans again. The DispatchVp glue's
//!   row in docs/TRUSTED.md states what this needs of the glue.
//! - The partition table's lock comes before it, never after: AssertInterrupt holds the table's
//!   lock, and the runs of DispatchVp and of an IPI's sender hold neither.
//! - No CPU holds two VPs' locks at once: after the ICR write releases the sender's, the send
//!   path samples each slot's destination under its lock, then takes each selected receiver's in turn.
//! - Every hold is short, and nothing inside it waits: no shootdown, no allocation, and no spin on
//!   a slot's claim, whose changes stay single atomic steps.
//!
//! Each write under the lock is one step of the VP's history (`history::LocalHistory`), whose
//! clock the lock's value holds, so that the APIC side at each step stays known. A stage B VP's
//! history starts at FinalizePartition's write of the APIC side that setup left in the VP's record,
//! and ends at DeleteVp's write of none, both under the partition table's lock; in setup, the
//! port's calls change the record's side inside their own transitions. The first write changes
//! nothing that the model sees. The VP port proves that FinalizePartition's write is in the slot's
//! history and that the side that it wrote is the VP's view as setup left it, the registers as
//! hv-spec's model reads them, the pending events, the NMI and the latches among them, and the
//! activity, so the slot's side right after that write is the model's VP; it keeps the write's
//! entry (`vps::Children`'s `starts`, hv-partition's `Vps::handed`). That no other write of the
//! side comes between CreateVp and the child's phase change in the directory, at the end of the
//! port's FinalizePartition (hv-partition's `Vps::finalize`), is the protocol's, and isn't proven:
//! no VP of a child in setup runs to send an IPI, since a dispatch refuses a child that the
//! directory shows in setup, and the port changes that phase only after its last write, and the
//! VMM's interrupts belong in the record's side, under the partition table's lock. So a sender
//! before the first write finds no VP. The composition takes the side from that phase change on: a
//! dispatch that races FinalizePartition may run the VP after it, before the call returns. A
//! sender between DeleteVp's discard of the record and its write of none writes the APIC side
//! before the VP goes. A dispatch always finds the side: FinalizePartition writes it before the
//! VP's first park, and DeleteVp writes none only once it discarded the VP, which it held idle.
//! The proofs don't see that, so a dispatch that finds none ends its run as hv's own return
//! (`plan::plan_take`).
//!
//! A sender's delivery only adds pending events, or drops a latched SIPI as an INIT latches, so it
//! writes the side's history with a `grow` (`history::grown`). Every other write, the VP's own
//! dispatch's, FinalizePartition's, and DeleteVp's, may drop events: it marks the side dirty
//! (`Local::dirty`), the dispatch's holds as they take the side, and `store` just before it
//! releases it. Some holds mark it and then write nothing, so the bit is an upper bound. The VP
//! port's holds of the side, its writes among them, mark the side with the port's mark instead
//! (`history::LocalHistory::clean`), which clears the clock's flag, and all but the finalized
//! scan's (`directory::slot::Slot::assert_at`) also clear the bit. While the side isn't dirty, its
//! events keep the mark's, but a latched SIPI (`history::LocalHistory::kept`).
//!
//! The lock's invariant also ties the vLAPIC to the APIC side's pending events (`tied`): hv-spec's
//! stage B VP derives the IRR and the pending NMI from its events, which also keep their sources,
//! so every write changes the vLAPIC and the events together, and a dispatch that plans from the
//! vLAPIC plans from the model's events. The side's latched INIT and SIPI are events too, above
//! the x86 vectors (hv-spec's `exit::init_event` and `sipi_event`), which its `init` and `sipi`
//! fields hold, so a write that changes neither keeps the events' latches as they are
//! (`lemma_tied_kept`). Those sources are ones that hv-spec permits at a child's VP (`sourced`):
//! the VMM, and the VPs of its partition, the VP itself among them. And it ties the timer's count
//! to the vLAPIC (`counted`), whose timer entry says whether a count may run.

use vstd::prelude::*;
use vstd::rwlock::{RwLock, RwLockPredicate};
use vstd::tokens::InstanceId;

pub mod access;
pub mod halt;
pub mod latch;
pub mod pin;
pub mod plan;
#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
pub mod regs;
pub mod send;
pub mod shut;
pub mod state;
pub mod timer;
pub mod untake;

#[cfg(verus_only)]
use hv_hwspec::bits::bits;
#[cfg(verus_only)]
use hv_hwspec::lapic::access::lvt_index;
#[cfg(verus_only)]
use hv_hwspec::lapic::mode::power_up;
#[cfg(verus_only)]
use hv_hwspec::lapic::regs::Lvt;
#[cfg(verus_only)]
use hv_hwspec::lapic::timer::{Count, count_power_up};
#[cfg(verus_only)]
use hv_spec::abi::apic::{irr, nmi_pending};
#[cfg(verus_only)]
use hv_spec::exit::{SIPI_SIGNAL, is_init, is_sipi};
use hv_spec::prim::VpRef;
use hv_spec::state::Event;
#[cfg(verus_only)]
use hv_spec::state::IrqSource;
use hv_vlapic::count::Counter;
#[cfg(verus_only)]
use hv_vlapic::count::spec::TICKS_MAX;
#[cfg(test)]
use hv_vlapic::regs::Reg;
#[cfg(verus_only)]
use hv_vlapic::regs::VERSION;
use hv_vlapic::vlapic::Vlapic;

pub mod history;

use history::LocalHistory;
#[cfg(verus_only)]
use history::LocalView;

verus! {

/// A stage B VP's activity, which hv keeps rather than the VP's control block: hv completes the
/// VP's HLT and keeps it halted, and applies the INIT that leaves it waiting for a SIPI.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Activity {
    Active,
    /// Halted by an HLT that hv completed, until it has an event that it can take.
    Halted,
    /// Waiting for a SIPI, after an INIT.
    WaitForSipi,
}

/// hv-spec's activity for `a`.
pub open spec fn activity_view(a: Activity) -> hv_spec::state::Activity {
    match a {
        Activity::Active => hv_spec::state::Activity::Active,
        Activity::Halted => hv_spec::state::Activity::Halted,
        Activity::WaitForSipi => hv_spec::state::Activity::WaitForSipi,
    }
}

/// A stage B VP's APIC side.
pub struct Local {
    pub vlapic: Vlapic,
    /// The count of the vLAPIC's timer in its one-shot and periodic modes, which the guest's
    /// accesses read and write (`access`). Without a clock (`rate`), it stays stopped.
    pub count: Counter,
    /// The rate of the clock that the count counts on: its ticks per tick of the root's TSC, as a
    /// 64.64 fixed-point number (`time::scaled`), or 0 for no clock. CreateVp gives it
    /// (`with_clock`), and it never changes.
    pub rate: u64,
    /// Whether the VP has an NMI pending.
    pub nmi: bool,
    /// Whether an INIT is latched for the VP.
    pub init: bool,
    /// The vector of the SIPI latched for the VP, if any.
    pub sipi: Option<u8>,
    pub activity: Activity,
    /// The VP's pending events that the APIC side keeps, with their sources, as hv-spec's VP has
    /// them: the vLAPIC's IRR keeps only their vectors.
    pub events: Ghost<Set<Event>>,
    /// Set if a write of the side that may have dropped pending events, more than a latched SIPI,
    /// came since the VP port last marked it (`history::Clock::dirty`, which the lock's invariant
    /// ties it to, one way). The dispatch's holds that may write the side set it as they take the
    /// side: its plans, halts, give-backs, latches, and vLAPIC write accesses. `store` sets it just
    /// before it releases the side. A new side has it set, and some holds set it and then write
    /// nothing: a write access that faults, and a dispatch whose checks refuse its latches while
    /// its timer isn't due. So it's an upper bound. A hold that only reads and a sender's delivery
    /// leave it. The port's holds of the side, its writes among them, clear it as they mark the side
    /// (`history::LocalHistory::clean`), but the finalized scan's holds
    /// (`directory::slot::Slot::assert_at`) mark the side and leave the bit: the lock needs it set
    /// only while the clock is dirty, which the mark clears.
    pub dirty: bool,
}

impl Local {
    /// VP `index`'s APIC side as CreateVp makes it (docs/abi.md, "Stage B"): its vLAPIC at
    /// power-up, in xAPIC mode, with the index as its x2APIC ID and VP 0 as the bootstrap
    /// processor, and the timer stopped, without a clock for its count; no event, NMI, INIT, or
    /// SIPI pending; and active. Its clear IRR is its events'.
    pub fn power_up(index: u32) -> (r: Self)
        ensures
            r.vlapic@.0 == 0xfee0_0800 | if index == 0 {
                0x100u64
            } else {
                0
            },
            r.vlapic@.1 == power_up(index, VERSION),
            r.vlapic@.2 == 0,
            r.count@ == count_power_up(),
            r.rate == 0,
            !r.nmi,
            !r.init,
            r.sipi is None,
            r.activity is Active,
            r.events@ == Set::<Event>::empty(),
            r.dirty,
            tied(r),
    {
        proof {
            proofs::lemma_power_up_tied(index, VERSION);
            proofs::lemma_stopped(power_up(index, VERSION).lvt, 0);
        }
        Local {
            vlapic: Vlapic::power_up(index, index == 0),
            count: Counter::power_up(),
            rate: 0,
            nmi: false,
            init: false,
            sipi: None,
            activity: Activity::Active,
            events: Ghost(Set::empty()),
            dirty: true,
        }
    }

    /// A new side with the clock of rate `rate` for its timer's count, or none if it's 0.
    pub fn with_clock(self, rate: u64) -> (r: Self)
        requires
            self.count@ == count_power_up(),
            tied(self),
        ensures
            tied(r),
            r == (Local { rate, ..self }),
    {
        proof {
            reveal(counted);
        }
        Local { rate, ..self }
    }
}

/// Event `e` is one of the latches that an APIC side whose fields are `init` and `sipi` holds: a
/// latched INIT if `init`, or a latched SIPI with `sipi`'s vector (hv-spec's `exit::is_init`,
/// `exit::sipi_event`).
pub open spec fn latch(e: Event, init: bool, sipi: Option<u8>) -> bool {
    ||| init && is_init(e)
    ||| sipi matches Some(v) && e.vector == SIPI_SIGNAL + v as nat
}

/// Pending events `events` hold a latched INIT or SIPI, as hv-spec's `exit::latched` says of a VP
/// with them.
pub open spec fn latched(events: Set<Event>) -> bool {
    exists|e: Event| #[trigger] events.contains(e) && (is_init(e) || is_sipi(e))
}

/// Pending events `after` hold the same events above the x86 vectors as `before`: the same
/// latches, as a write that changes only the vLAPIC's vectors and the NMI's leaves them.
pub open spec fn same_latches(before: Set<Event>, after: Set<Event>) -> bool {
    forall|e: Event|
        #![trigger after.contains(e)]
        #![trigger before.contains(e)]
        e.vector >= 256 ==> (after.contains(e) == before.contains(e))
}

/// Count `c` is as hv-vlapic's `Counter` keeps it with a vLAPIC whose LVT is `lvt` (`Counter::wf`),
/// and without a clock (`rate`, `Local::rate`) it's stopped, both its registers 0. It's opaque, and
/// takes no more of the side than it reads, so a hold that leaves the three keeps it as it is, and
/// only one that may change them needs a proof (`proofs::lemma_counted`).
#[verifier::opaque]
pub open spec fn counted(c: Count, lvt: Seq<u32>, rate: u64) -> bool {
    &&& c.initial != 0 ==> bits(lvt[lvt_index(Lvt::Timer)] as u64, 18, 17) < 2
    &&& c.end matches Some(end) ==> c.initial != 0 && end <= TICKS_MAX
    &&& rate == 0 ==> c == count_power_up()
}

/// APIC side `l`'s vLAPIC holds the IRR and the pending NMI that its pending events give, as
/// hv-spec's stage B VP derives both from its events (`abi::apic::irr`, `nmi_pending`): the IRR
/// holds exactly the vectors from 16 to 255 of the events, and the NMI pends exactly while an
/// event of vector 2 does. None of the events is the VMM's PIC's, whose vector the run page keeps.
/// Each has an x86 vector, below 256, or is a latch that the side's fields hold (`latch`), and
/// each latch that they hold is among them: a latched INIT if `init`, and a latched SIPI with
/// `sipi`'s vector, whose events, all with that vector, give the SIPI that hv-spec's dispatch
/// applies (`hypercall::vp::sipi_vector`). And its timer's count goes with its vLAPIC (`counted`).
pub open spec fn tied(l: Local) -> bool {
    &&& irr(l.events@) == l.vlapic@.1.ints.irr
    &&& l.nmi == nmi_pending(l.events@)
    &&& forall|e: Event| #[trigger]
        l.events@.contains(e) ==> !(e.source is Pic) && (e.vector < 256 || latch(e, l.init, l.sipi))
    &&& l.init ==> exists|e: Event| #[trigger] l.events@.contains(e) && is_init(e)
    &&& l.sipi matches Some(v) ==> exists|e: Event| #[trigger]
        l.events@.contains(e) && e.vector == SIPI_SIGNAL + v as nat
    &&& counted(l.count@, l.vlapic@.1.lvt, l.rate)
}

/// What APIC side `local` is, as hv-spec's stage B VP takes it (`history::LocalView`), or `None`
/// for a slot without a stage B VP.
pub open spec fn view_of(local: Option<Local>) -> Option<LocalView> {
    match local {
        Some(l) => Some(
            LocalView {
                apic: l.vlapic@.1,
                base: l.vlapic@.0,
                deadline: l.vlapic@.2,
                count: l.count@,
                held: l.count.held(),
                rate: l.rate,
                events: l.events@,
                activity: activity_view(l.activity),
            },
        ),
        None => None,
    }
}

/// Event `e` comes from a source that hv-spec permits at a VP of partition `p`, a child's
/// (`State::permitted_source`): the VMM, or one of `p`'s VPs.
pub open spec fn from_child(e: Event, p: nat) -> bool {
    e.source is Vmm || (e.source matches IrqSource::Vp { from } && from.partition == p)
}

/// Every event of `events` comes from a source that hv-spec permits at a VP of partition `p`
/// (`from_child`). It's opaque, so that the lock's invariant brings no quantifier into the proofs
/// of its holds, which keep it through `lemma_sourced`.
#[verifier::opaque]
pub open spec fn sourced(events: Set<Event>, p: nat) -> bool {
    forall|e: Event| #[trigger] events.contains(e) ==> from_child(e, p)
}

/// Events `after` that each come from `before`, or from a source that hv-spec permits at a VP of
/// partition `p`, are sourced there if `before`'s are.
pub proof fn lemma_sourced(before: Set<Event>, after: Set<Event>, p: nat)
    requires
        sourced(before, p),
        forall|e: Event| #[trigger] after.contains(e) ==> before.contains(e) || from_child(e, p),
    ensures
        sourced(after, p),
{
    reveal(sourced);
}

/// What `sourced` says of each event: it comes from a source that hv-spec permits at a VP of
/// partition `p`.
pub proof fn lemma_sourced_events(events: Set<Event>, p: nat)
    requires
        sourced(events, p),
    ensures
        forall|e: Event| #[trigger] events.contains(e) ==> from_child(e, p),
{
    reveal(sourced);
}

/// What the lock in a VP's slot holds: the VP's APIC side, or none, and the token of its history's
/// clock (`history::LocalHistory`), whose now is that APIC side.
pub struct LocalCell {
    pub local: Option<Local>,
    pub clock: Tracked<LocalHistory::clock>,
}

/// The predicate of the lock that holds a VP's APIC side (`directory::slot::Slot::local`): the
/// clock is of the history instance `inst`, its APIC side now is the lock's, and the lock's APIC
/// side, if any, is tied (`tied`), with events from sources that hv-spec permits at `vp`
/// (`sourced`), and dirty if the clock is (`Local::dirty`). `vp` is the VP whose slot holds the
/// lock, from which its APIC side's own new vectors, a SELF IPI's, the timer's, and the error
/// interrupt's, pend.
pub ghost struct LocalPred {
    pub inst: InstanceId,
    pub vp: VpRef,
}

impl RwLockPredicate<LocalCell> for LocalPred {
    open spec fn inv(self, c: LocalCell) -> bool {
        &&& c.clock@.instance_id() == self.inst
        &&& c.clock@.value().now == view_of(c.local)
        &&& c.local matches Some(l) ==> {
            &&& tied(l)
            &&& sourced(l.events@, self.vp.partition)
            &&& c.clock@.value().dirty ==> l.dirty
        }
    }
}

/// Puts `local` in the lock of a VP's slot, whose history is `instance`'s, as one write of the
/// history, which the returned entry records and which marks the side dirty: FinalizePartition's
/// APIC side, which the VP's record held in setup, or DeleteVp's none. It writes the side with the
/// port's `seal` of it, which it unseals first.
// Only ghost code reads `instance` and `seal`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub fn store(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    local: Option<Local>,
    Tracked(seal): Tracked<&mut LocalHistory::sealed>,
) -> (entry: Tracked<LocalHistory::history>)
    requires
        lock.pred().inst == instance@.id(),
        local matches Some(l) ==> tied(l) && sourced(l.events@, lock.pred().vp.partition),
        old(seal).instance_id() == instance@.id(),
    ensures
        entry@.instance_id() == instance@.id(),
        entry@.value() == view_of(local),
        final(seal).instance_id() == instance@.id(),
{
    let (cell, handle) = lock.acquire_write();
    let LocalCell { local: _, clock: Tracked(mut clock) } = cell;
    let mut local = local;
    if let Some(l) = &mut local {
        l.dirty = true;
    }
    let ghost v = view_of(local);
    proof {
        instance.borrow().unseal(&mut *seal);
    }
    let tracked entry = instance.borrow().write(v, &mut clock, &*seal);
    handle.release_write(LocalCell { local, clock: Tracked(clock) });
    Tracked(entry)
}

} // verus!

#[cfg(test)]
impl Local {
    /// Starts the timer's count from 10, in the entry's mode, as the guest's write of the initial
    /// count does once it reaches the count.
    pub(crate) fn start_count(&mut self) {
        let regs = self.vlapic.registers();
        self.count.write(regs, Reg::InitialCount, 10, 0);
    }

    /// What the timer's initial and current counts read as the count starts (`start_count`).
    pub(crate) fn counts(&self) -> [u32; 2] {
        let regs = self.vlapic.registers();
        [Reg::InitialCount, Reg::CurrentCount].map(|r| self.count.read(regs, r, 0))
    }
}
