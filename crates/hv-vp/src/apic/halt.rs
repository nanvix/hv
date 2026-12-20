// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv does with a stage B VP that halted, or waits for a SIPI, when it would enter it
//! (docs/architecture/vlapic.md, "Halts and wakes"; hv-spec's `exit::halt_decision`): a latched
//! INIT or SIPI goes first, and ends the run `interrupted`, so that the VP's next dispatch applies
//! it; otherwise hv enters the VP again, active, if it has something that it can take; otherwise
//! the dispatch ends with the interrupt window's exit, if the VMM asked for the window and the VP
//! could take its PIC's interrupt; otherwise it ends `halted`.
//!
//! hv decides in one hold of the VP's lock, at the VP's HLT (`hold`) and at the dispatch of a VP
//! that sleeps, whose hold also applies the VP's latched INIT and SIPI first, so that no latch is
//! left for its decision (`dispatch::latch`). In the hold, the timer expires first if it's due, as
//! a write of its own (hv-spec's `Step::Expire`), so that the decision sees its vector; then a
//! dispatch's NMI from the run page pends, so that DispatchVp's take of it and its decision share
//! the hold, as its one hv-spec step does; and the decision is the hold's last write, which leaves
//! the VP active if it wakes, and halted at its HLT otherwise. A sender that delivered before the
//! hold gave the decision its event; one that delivers after it finds the VP halted, if the
//! decision left it halted, and otherwise reaches the VP's next plan, as for any running VP
//! (`apic`'s rules).

use vstd::prelude::*;
use vstd::rwlock::RwLock;

#[cfg(verus_only)]
use hv_spec::exit::written_events;
use hv_spec::prim::VpRef;
#[cfg(verus_only)]
use hv_spec::state::{Event, IrqSource};
use hv_virt::event::{Injection, Interruptibility};

use super::history::LocalHistory;
use super::plan::Entries;
use super::{Activity, Local, LocalCell, LocalPred};
#[cfg(verus_only)]
use super::{tied, view_of};

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_keep_ghost)]
use spec::{decision, holds};

verus! {

/// What hv does with a stage B VP that halted, or waits for a SIPI, when it would enter it
/// (hv-spec's `exit::Halt`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Halt {
    /// The VP has a latched INIT or SIPI: the run ends `interrupted`, and the VP's next dispatch
    /// applies it.
    Interrupt,
    /// hv enters the VP again, active, for what it can take.
    Wake,
    /// The dispatch ends with the interrupt window's exit, for the VMM's PIC.
    Window,
    /// The dispatch ends `halted`.
    Sleep,
}

/// What a halt decision reads beside the VP's APIC side: its delivery to redo (its pending
/// interruption), whether its VMM asked for an exception (its pending event 0), what blocks its
/// events, whether its next entry delivers a debug exception first, and whether its VMM asked for
/// the interrupt window.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Waiting {
    pub redo: Option<Injection>,
    pub exception: bool,
    pub state: Interruptibility,
    pub debug: bool,
    pub window: bool,
}

/// The decision for APIC side `l`, whose VP halted, with `w` and the PIC's vector `pic` in its run
/// page (`spec::decision`), which holds no latch.
pub(crate) fn decide(l: &Local, w: Waiting, pic: Option<u8>) -> (d: Halt)
    requires
        tied(*l),
        !l.init && l.sipi is None,
    ensures
        d == decision(hv_spec::state::Activity::Halted, view_of(Some(*l))->Some_0, w, pic),
{
    proof {
        super::proofs::lemma_latched(*l);
    }
    let takes = w.state.can_take(Injection::Interrupt { vector: 0 });
    let delivery = match w.redo {
        Some(e) => w.state.can_take(e),
        None => false,
    };
    let now = delivery || w.exception || (!w.state.shadow && w.debug);
    let accepts = l.vlapic.accepts_pic();
    let interrupt = if accepts && pic.is_some() {
        pic
    } else {
        l.vlapic.pending()
    };
    let event = w.redo.is_none() && ((l.nmi && w.state.can_take(Injection::Nmi)) || (
    interrupt.is_some() && takes));
    if now || event {
        Halt::Wake
    } else if w.window && w.redo.is_none() && takes && accepts {
        Halt::Window
    } else {
        Halt::Sleep
    }
}

/// Decides, in one hold of the lock of stage B VP `vp`, whose APIC side and history are `lock`'s
/// and `instance`'s, what hv does with the VP if it halts at its HLT (`halting`), or if its side
/// says that it's halted or waits for a SIPI, as `spec::holds` says. `vp` is the VP whose slot
/// holds `lock` (`LocalPred::vp`): the timer's expiry pends its events from it. The hold expires
/// the timer first if it's due at `tsc`, the VP's TSC now (the root's plus the partition's offset,
/// wrapping), with a write of its own; then it pends the VMM's NMI if `nmi` (the run page's, at a
/// dispatch); then it decides from the side, `w` and the PIC's vector `pic` in the VP's run page
/// (`spec::decision`): the VP is active again if it wakes, and halted at its HLT otherwise, and
/// waits for a SIPI as it did; a latched INIT or SIPI, which the decision puts first, stays latched
/// for the VP's next dispatch. Its last write is unchanged, a stutter, if nothing changed. It
/// returns `Some` of the decision, `Some(None)` for an active VP that doesn't halt, and `None` for
/// a slot that holds no APIC side, which it leaves as it is.
// Only ghost code reads `instance`, and plain builds erase ghost code; the decision needs each of
// its eight inputs.
#[allow(unused_variables, clippy::too_many_arguments)]
pub fn hold(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    Tracked(seal): Tracked<&LocalHistory::sealed>,
    Ghost(vp): Ghost<VpRef>,
    nmi: bool,
    halting: bool,
    w: Waiting,
    pic: Option<u8>,
    tsc: u64,
) -> (r: (Option<Option<Halt>>, Tracked<Entries>))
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
                vp,
                nmi,
                halting,
                w,
                pic,
                tsc,
                d,
            )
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
    let ghost (first, found) = (l, view_of(Some(l))->Some_0);
    proof {
        l.vlapic.lemma_wf();
        l.vlapic.lemma_ids();
    }
    let tracked mut before = start;
    if l.vlapic.expire(tsc) {
        l.events = Ghost(written_events(l.events@, l.vlapic@.1, vp));
        let ghost expired = view_of(Some(l))->Some_0;
        proof {
            super::proofs::lemma_written_sourced(found.events, l.vlapic@.1, vp);
            super::proofs::lemma_written_latches(found.events, l.vlapic@.1, vp);
            super::plan::proofs::lemma_expiry_tied(found, vp, tsc, expired);
            before = instance.borrow().write(Some(expired), &mut clock, seal);
        }
    }
    let ghost read = view_of(Some(l))->Some_0;
    proof {
        l.vlapic.lemma_wf();
    }
    if nmi {
        l.nmi = true;
        l.events = Ghost(l.events@.insert(Event { source: IrqSource::Vmm, vector: 2 }));
        proof {
            super::proofs::lemma_inserted_sourced(
                read.events,
                Event { source: IrqSource::Vmm, vector: 2 },
                vp.partition,
            );
            super::proofs::lemma_vector_latches(
                read.events,
                Event { source: IrqSource::Vmm, vector: 2 },
            );
            super::send::proofs::lemma_nmi_tied(read, IrqSource::Vmm);
        }
    }
    proof {
        super::proofs::lemma_same_latches(read.events, l.events@, first.events@);
        super::proofs::lemma_tied_kept(first, l);
        super::proofs::lemma_latched(l);
    }
    let asleep = if halting {
        Activity::Halted
    } else {
        l.activity
    };
    let d = if let Activity::Active = asleep {
        None
    } else if l.init || l.sipi.is_some() {
        Some(Halt::Interrupt)
    } else if let Activity::Halted = asleep {
        Some(decide(&l, w, pic))
    } else {
        Some(Halt::Sleep)
    };
    l.activity = match d {
        Some(Halt::Wake) => Activity::Active,
        _ => asleep,
    };
    let tracked after = instance.borrow().write(view_of(Some(l)), &mut clock, seal);
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    (Some(d), Tracked((start, before, after)))
}

} // verus!
