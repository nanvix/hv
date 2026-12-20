// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A dispatch's plan for a stage B VP's next entry, from the VP's APIC side, and its take of what
//! the plan injects, in one hold of the VP's lock (docs/architecture/vlapic.md, "Running a stage B
//! VP"). A sender between a plan and its take could add a higher vector, which the take would then
//! pass over, so the two share the hold, which ends before the entry (`apic`'s rules).
//!
//! In the hold, the timer expires first if it's due, as a write of its own (hv-spec's
//! `Step::Expire`). Then the plan reads the APIC side, and the take is the hold's last write
//! (`Step::Inject`), an unchanged one, a stutter, when the plan injects nothing fresh. A hold that
//! finds no APIC side, which a dispatch never does (`apic`), a VP that isn't active, which a run
//! never plans for, since hv decides first whether a halted VP wakes (`halt`), or a latched INIT
//! or SIPI, which the VP's next dispatch applies, changes nothing and writes the side back
//! unchanged, a stutter, and the dispatch ends the run as for an entry that the gate held back,
//! with the VP as it was (hv-spec's `Exit::Yield`). So a VP with a latch never runs on, even one
//! that sent itself an INIT, which no kick ends.

use vstd::prelude::*;
use vstd::rwlock::RwLock;

#[cfg(verus_only)]
use hv_spec::exit::{untaken, written_events};
use hv_spec::prim::VpRef;
#[cfg(verus_only)]
use hv_spec::state::{Event, IrqSource};
use hv_virt::event::{Injection, Interruptibility, Plan, plan};

use super::history::LocalHistory;
use super::{Activity, LocalCell, LocalPred};
#[cfg(verus_only)]
use super::{latched, view_of};

#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_keep_ghost)]
use spec::{accepts_pic, plans, vlapic_regs_wf};

verus! {

/// The entries of a stage B VP's APIC history that a plan read and wrote (`plan_take`): the APIC
/// side as the hold found it, the one that the plan read, which is the timer's expiry's if the
/// timer expired and the first otherwise, and the hold's last write.
pub type Entries = (LocalHistory::history, LocalHistory::history, LocalHistory::history);

/// What a plan's hold gives its run (`plan_take`): the plan; whether it injects the PIC's vector
/// fresh (`pic`), which the run then takes from the run page; whether the vLAPIC accepts the
/// PIC's interrupts (`accepts`), which the VMM's interrupt window waits for; and the vLAPIC's armed
/// deadline as the hold leaves it (`deadline`, `Vlapic::armed_deadline`), in the guest's TSC, which
/// the run compares with hvdrv's (`timer::rearms`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Taken {
    pub plan: Plan,
    pub pic: bool,
    pub accepts: bool,
    pub deadline: Option<u64>,
}

/// Plans the next entry of a stage B VP, `vp`, whose APIC side and history are `lock`'s and
/// `instance`'s, and takes what the plan injects fresh, in one hold. `vp` is the VP whose slot
/// holds `lock` (`LocalPred::vp`): the timer's expiry pends its events from it. `redo` is the VP's
/// delivery to redo, `state` what blocks its events, `debug` whether its entry delivers a debug
/// exception first, `pic` the PIC's vector in its run page, if any, and `tsc` its TSC now, the
/// guest's (the root's plus the partition's offset, wrapping), if its timer is to expire when it's
/// due. The plan injects what hv-virt's `plan` chooses from the delivery to redo, the VP's NMI, and
/// the interrupt that its APIC side gives (`spec::interrupt`), and the take leaves the side as
/// `spec::taken` says. The plan's windows are `plan`'s, but the PIC's vector, injected fresh,
/// leaves the interrupt window open for the vLAPIC's pending vector, if any. It returns the plan,
/// with whether it injects the PIC's vector fresh, which the caller takes from the run page,
/// whether the vLAPIC accepts the PIC's interrupts, and the timer's armed deadline as the hold
/// leaves it (`Taken`), or `None` for a slot that holds no APIC side, one whose VP isn't active,
/// or one with a latched INIT or SIPI, which it leaves as it is: a halted VP's plan waits for hv's
/// decision that it wakes (`halt`), which makes it active, and a latched one's for its next
/// dispatch, which applies the latches. The vLAPICs of the side that the hold found and of the one
/// that the plan read are as hv-vlapic's always are (`spec::vlapic_regs_wf`), so that hv-spec's
/// model of the VP reads them (`switch::stage_b::side::lemma_apic_of_b`).
// Only ghost code reads `instance`, and plain builds erase ghost code; the plan needs each of its
// eight inputs.
#[allow(unused_variables, clippy::too_many_arguments)]
pub fn plan_take(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    Tracked(seal): Tracked<&LocalHistory::sealed>,
    Ghost(vp): Ghost<VpRef>,
    redo: Option<Injection>,
    state: Interruptibility,
    debug: bool,
    pic: Option<u8>,
    tsc: Option<u64>,
) -> (r: (Option<Taken>, Tracked<Entries>))
    requires
        lock.pred().inst == instance@.id(),
        seal.instance_id() == instance@.id(),
        !seal.value(),
        vp == lock.pred().vp,
    ensures
        r.1@.0.instance_id() == instance@.id(),
        r.1@.1.instance_id() == instance@.id(),
        r.1@.2.instance_id() == instance@.id(),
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
                vp,
                redo,
                state,
                debug,
                pic,
                tsc,
                t.plan,
                t.pic,
            )
            &&& t.accepts == accepts_pic(r.1@.1.value()->Some_0)
            &&& vlapic_regs_wf(r.1@.0.value()->Some_0)
            &&& vlapic_regs_wf(r.1@.1.value()->Some_0)
        },
{
    let (cell, handle) = lock.acquire_write();
    let LocalCell { local: held, clock: Tracked(mut clock) } = cell;
    let tracked start = instance.borrow().observe(&clock);
    let mut l = match held {
        Some(l) => l,
        None => {
            let tracked after = instance.borrow().write(None, &mut clock, seal);
            handle.release_write(LocalCell { local: None, clock: Tracked(clock) });
            return (None, Tracked((start, start, after)));
        },
    };
    l.dirty = true;
    proof {
        super::proofs::lemma_latched(l);
    }
    if !matches!(l.activity, Activity::Active) || l.init || l.sipi.is_some() {
        let tracked after = instance.borrow().write(view_of(Some(l)), &mut clock, seal);
        handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
        return (None, Tracked((start, start, after)));
    }
    let ghost (first, found) = (l, view_of(Some(l))->Some_0);
    proof {
        l.vlapic.lemma_wf();
        l.vlapic.lemma_ids();
    }
    let tracked mut before = start;
    let expired = match tsc {
        Some(t) => l.vlapic.expire(t),
        None => false,
    };
    if expired {
        l.events = Ghost(written_events(l.events@, l.vlapic@.1, vp));
        let ghost after_expiry = view_of(Some(l))->Some_0;
        proof {
            super::proofs::lemma_written_sourced(found.events, l.vlapic@.1, vp);
            super::proofs::lemma_written_latches(found.events, l.vlapic@.1, vp);
            proofs::lemma_expiry_tied(found, vp, tsc->Some_0, after_expiry);
            before = instance.borrow().write(Some(after_expiry), &mut clock, seal);
        }
    }
    let ghost read = view_of(Some(l))->Some_0;
    proof {
        l.vlapic.lemma_wf();
        l.vlapic.lemma_ids();
    }
    let accepted = l.vlapic.accepts_pic();
    let interrupt = if accepted && pic.is_some() {
        pic
    } else {
        l.vlapic.pending()
    };
    let mut p = plan(redo, l.nmi, interrupt, state, debug);
    let mut from = false;
    if redo.is_none() {
        match p.inject {
            Some(Injection::Nmi) => {
                l.nmi = false;
                l.events = Ghost(untaken(l.events@, Event { source: IrqSource::Vmm, vector: 2 }));
                proof {
                    super::proofs::lemma_untaken_sourced(
                        read.events,
                        Event { source: IrqSource::Vmm, vector: 2 },
                        vp.partition,
                    );
                    super::proofs::lemma_vector_latches(
                        read.events,
                        Event { source: IrqSource::Vmm, vector: 2 },
                    );
                    proofs::lemma_nmi_taken(read);
                }
            },
            Some(Injection::Interrupt { vector }) => {
                let pics = match pic {
                    Some(v) => accepted && v == vector,
                    None => false,
                };
                if pics {
                    from = true;
                    // The PIC's vector went ahead of the vLAPIC's, which the VP can take as soon
                    // as it can take the PIC's: its window brings the VP back for it.
                    p.interrupt_window = l.vlapic.pending().is_some();
                } else {
                    proof {
                        proofs::lemma_vector_taken(read, vector);
                        super::proofs::lemma_untaken_sourced(
                            read.events,
                            Event { source: IrqSource::Vmm, vector: vector as nat },
                            vp.partition,
                        );
                        super::proofs::lemma_vector_latches(
                            read.events,
                            Event { source: IrqSource::Vmm, vector: vector as nat },
                        );
                    }
                    l.vlapic.dispatch(vector);
                    l.events = Ghost(
                        untaken(l.events@, Event { source: IrqSource::Vmm, vector: vector as nat }),
                    );
                }
            },
            _ => {},
        }
    }
    let ghost left = view_of(Some(l));
    let deadline = l.vlapic.armed_deadline();
    let tracked after = instance.borrow().write(left, &mut clock, seal);
    proof {
        super::proofs::lemma_same_latches(read.events, l.events@, first.events@);
        super::proofs::lemma_tied_kept(first, l);
    }
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    (
        Some(Taken { plan: p, pic: from, accepts: accepted, deadline }),
        Tracked((start, before, after)),
    )
}

} // verus!
