// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The hold of a stage B VP's lock in which its dispatch applies the VP's latched INIT and SIPI
//! and decides what hv does with the VP, once the dispatch took the VMM's inputs and the VP passed
//! the checks, as hv-spec's DispatchVp does in one step (`hypercall::vp::apply_latches`,
//! `exit::halt_decision`; docs/architecture/vlapic.md, "INIT and SIPI"). In the hold, the timer
//! expires first if it's due, in a write of its own (hv-spec's `Step::Expire`). Then the latches
//! apply to the VP's record (`signal::child`), and the record that they give must pass the checks
//! too (hv-spec's `latched_valid`). If it fails them, the dispatch fails with
//! INVALID_REGISTER_VALUE and changes nothing: the record takes back what INIT and the SIPI
//! replaced (`signal::child::restore`), and the hold writes nothing more, so the latches stay, the
//! run page's NMI doesn't pend, and the vLAPIC keeps its registers. Otherwise the run page's NMI
//! pends, the latches apply to the APIC side (`apic::Local::apply_latches`), and hv decides for a
//! VP that's halted, or waits for a SIPI, from the side and the record that the latches left
//! (`apic::halt::spec::decision`), in the hold's last write. An INIT that applies also drops the
//! VP's cached translations, as a processor's INIT flushes its TLBs: the dispatch flushes the VP's
//! tag before its next entry, whatever CPU it last ran on.

use vstd::prelude::*;
use vstd::rwlock::RwLock;

#[cfg(verus_only)]
use hv_abi_verus::register::register_name as name;
#[cfg(verus_only)]
use hv_spec::state::{Event, IrqSource};
use hv_virt::block::ControlBlock;
use hv_virt::event::debug_pending;
use hv_virt::guest::Reg;
use hv_virt::processor::Processor;

use super::invalid;
#[cfg(verus_keep_ghost)]
use super::model::lemma_redo_some;
#[cfg(verus_keep_ghost)]
use super::spec::checks_fail;
use crate::apic::halt::{Halt, Waiting, decide};
use crate::apic::history::LocalHistory;
#[cfg(verus_keep_ghost)]
use crate::apic::latch::spec::applied;
use crate::apic::plan::Entries;
#[cfg(verus_keep_ghost)]
use crate::apic::proofs::{
    lemma_inserted_sourced, lemma_latched, lemma_tied_kept, lemma_tied_view, lemma_vector_latches,
};
#[cfg(verus_keep_ghost)]
use crate::apic::send::proofs::lemma_nmi_tied;
use crate::apic::timer::Now;
use crate::apic::{Activity, LocalCell, LocalPred};
#[cfg(verus_only)]
use crate::apic::{Local, lemma_sourced, tied, view_of};
use crate::child::Host;
#[cfg(verus_keep_ghost)]
use crate::child::{Decided, Latched, both_pending};
use crate::directory::Records;
use crate::exits::MsrRules;
use crate::exits::cpuid::signature;
#[cfg(verus_only)]
use crate::inputs::lemma_kept_trans;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::signal::child::proofs::{
    lemma_init_held, lemma_init_name, lemma_start_held, lemma_start_names,
};
#[cfg(verus_keep_ghost)]
use crate::signal::child::spec::{INITS, init_name, none_init};
use crate::signal::child::{init, restore, save, start};
#[cfg(verus_keep_ghost)]
use crate::switch::halt::{lemma_decided, waiting};
#[cfg(verus_keep_ghost)]
use crate::switch::latch::lemma_latched_ok;
#[cfg(verus_only)]
use crate::vps::regs::Loc;
#[cfg(verus_only)]
use crate::vps::regs::spec::{at, kept, loc, placed};
#[cfg(verus_keep_ghost)]
use crate::vps::xsave::spec::xstate_ok;

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// What `latch_hold` returns: hv's decision for the VP, none if the hold refuses it, whether a
/// latched INIT applied, the entries of the VP's history that the hold found and wrote, and, for
/// the proofs, the record that the latches gave.
pub type Held<B> = (Option<Option<Halt>>, bool, Tracked<Entries>, Ghost<Record<B>>);

/// What `latch_record` returns: whether the record fails the checks, and, for the proofs, the
/// record between INIT and the SIPI, and the record that they give.
type Recorded<B> = (bool, Ghost<Record<B>>, Ghost<Record<B>>);

/// Applies the latched INIT and SIPI of the stage B VP of record `rec`, whose dispatch took the
/// VMM's inputs into the record, and decides what hv does with the VP, in one hold of the VP's
/// lock `lock`, whose APIC side and history are `lock`'s and `instance`'s, with `nmi` the run
/// page's NMI, `pic` the PIC's vector in the run page, `window` the VMM's request for the interrupt
/// window, and `now` the time, at which the timer expires first if it's due. INIT applies first,
/// then a SIPI that starts the VP: one that INIT left waiting for it, or that waited already
/// (`apic::latch::spec::started`). The record that they give must pass DispatchVp's checks of its
/// state, with MSR rules `rules` (`super::invalid`), as the record that the hold gets does, so a
/// record that it hands on for a run passes them (`super::spec::checks_fail`); it returns `None`
/// if it fails them, with every place of the record holding its value from before the latches,
/// and no write of the VP's history after the timer's expiry, whose write it states as for a
/// dispatch that succeeds (`spec::expiry`). Otherwise it returns `Some` of hv's decision for the
/// VP from the side and the record that the latches left, `None` for a VP that they leave active,
/// as `spec::latch_holds` says, or of `Halt::Interrupt`, hv's own return, for a slot that holds no
/// APIC side, which a dispatch never finds, and whether an INIT applied. A processor's INIT
/// flushes its TLBs, so an INIT that applies leaves the record with no CPU whose translations are
/// current for the VP (`Record::last_cpu`, as a call that sets the VP's registers does), and the
/// dispatch's flush decision flushes the VP's tag before its next entry
/// (`super::Binding::stale`). It also returns the entries of the VP's history that the hold found,
/// that it wrote at the timer's expiry, or found if the timer didn't expire, and that it wrote
/// last, all of `instance`'s, and the record that the latches gave, which it checked: it refuses
/// exactly where that record fails the checks. The expiry pends its events from the VP whose lock
/// it is (`apic::LocalPred::vp`).
// Only ghost code reads the history's instance, and plain builds erase ghost code; the hold needs
// each of its ten inputs.
#[allow(unused_variables, clippy::too_many_arguments)]
pub fn latch_hold<P: Processor, H: Host<P::Block>, M: Records<Record<P::Block>>>(
    cpu: &P,
    rec: &mut Record<P::Block>,
    host: &H,
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    Tracked(seal): Tracked<&LocalHistory::sealed>,
    nmi: bool,
    pic: Option<u8>,
    window: bool,
    now: Now,
    rules: MsrRules,
) -> (r: Held<P::Block>)
    requires
        lock.pred().inst == instance@.id(),
        seal.instance_id() == instance@.id(),
        !seal.value(),
        old(rec).areas::<M>(),
        xstate_ok(*old(rec)),
        !checks_fail(cpu, *old(rec), rules),
        pic matches Some(v) ==> 16 <= v,
    ensures
        final(rec).areas::<M>(),
        r.0 is None <==> checks_fail(cpu, r.3@, rules),
        r.0 is Some ==> *final(rec) == (Record { last_cpu: final(rec).last_cpu, ..r.3@ }),
        kept(*old(rec), Record { last_cpu: old(rec).last_cpu, ..*final(rec) }),
        final(rec).last_cpu == if r.1 {
            None
        } else {
            old(rec).last_cpu
        },
        r.1 ==> r.0 is Some,
        xstate_ok(*final(rec)),
        r.2@.0.instance_id() == instance@.id(),
        r.2@.1.instance_id() == instance@.id(),
        r.2@.2.instance_id() == instance@.id(),
        r.2@.1.value() matches Some(l) ==> spec::latched_as(*old(rec), l, nmi, pic, r.3@),
        r.0 is None ==> {
            &&& forall|m: Loc|
                #![trigger at(*final(rec), m)]
                placed(m) ==> at(*final(rec), m) == at(*old(rec), m)
            &&& final(rec).redo_pic == old(rec).redo_pic
            &&& r.2@.1.key() == r.2@.0.key() || r.2@.1.key() == r.2@.0.key() + 1
            &&& r.2@.2.key() == r.2@.1.key()
            &&& r.2@.2.value() == r.2@.1.value()
            &&& r.2@.0.value() is Some
            &&& r.2@.1.value() is Some
            &&& spec::expiry(
                r.2@.0.value()->Some_0,
                r.2@.1.value()->Some_0,
                r.2@.1.key() == r.2@.0.key(),
                lock.pred().vp,
                now,
            )
        },
        r.0 matches Some(d) ==> if r.2@.0.value() is None {
            d == Some(Halt::Interrupt) && r.2@.2 == r.2@.0
        } else {
            &&& r.2@.1.value() is Some
            &&& r.2@.2.value() is Some
            &&& r.2@.1.key() == r.2@.0.key() || r.2@.1.key() == r.2@.0.key() + 1
            &&& r.2@.2.key() == r.2@.1.key() + 1
            &&& spec::latch_holds(
                r.2@.0.value()->Some_0,
                r.2@.1.value()->Some_0,
                r.2@.2.value()->Some_0,
                r.2@.1.key() == r.2@.0.key(),
                lock.pred().vp,
                nmi,
                waiting(*final(rec), window),
                pic,
                now,
                d,
            )
        },
{
    let ghost vp = lock.pred().vp;
    let (cell, handle) = lock.acquire_write();
    let LocalCell { local: held, clock: Tracked(mut clock) } = cell;
    let tracked found = instance.borrow().observe(&clock);
    let mut l = match held {
        Some(l) => l,
        None => {
            handle.release_write(LocalCell { local: None, clock: Tracked(clock) });
            return (
                Some(Some(Halt::Interrupt)),
                false,
                Tracked((found, found, found)),
                Ghost(*rec),
            );
        },
    };
    l.dirty = true;
    let ghost start = view_of(Some(l))->Some_0;
    proof {
        lemma_tied_view(l);
        l.vlapic.lemma_wf();
        l.vlapic.lemma_ids();
    }
    let tracked mut before = found;
    if l.expire(now, Ghost(vp)) {
        proof {
            before = instance.borrow().write(view_of(Some(l)), &mut clock, seal);
        }
    }
    proof {
        l.vlapic.lemma_wf();
        l.vlapic.lemma_ids();
    }
    // The side as the lock holds it now, which a refusal leaves.
    let ghost read = l;
    proof {
        assert(before.value() == view_of(Some(read)));
        assert(spec::expiry(
            start,
            view_of(Some(read))->Some_0,
            before.key() == found.key(),
            vp,
            now,
        )) by {
            reveal(spec::expiry);
        }
    }
    let init_latched = l.init;
    let starts = if l.init || matches!(l.activity, Activity::WaitForSipi) {
        l.sipi
    } else {
        None
    };
    let ghost taken = *rec;
    let (refused, Ghost(mid), Ghost(latched)) = latch_record::<P, M>(
        cpu,
        rec,
        init_latched,
        starts,
        rules,
    );
    // The latches apply to the side with the run page's NMI pended, which the hold writes only if
    // the record that they give passes the checks, and is hv-spec's application either way.
    let ghost nmi_event = Event { source: IrqSource::Vmm, vector: 2 };
    let ghost pended = if nmi {
        Local { nmi: true, events: Ghost(read.events@.insert(nmi_event)), ..read }
    } else {
        read
    };
    proof {
        let pre = view_of(Some(read))->Some_0;
        lemma_tied_view(read);
        if nmi {
            lemma_vector_latches(pre.events, nmi_event);
            lemma_nmi_tied(pre, IrqSource::Vmm);
            lemma_tied_kept(read, pended);
        }
        lemma_latched_ok(taken, mid, latched, pended, pic);
        assert(view_of(Some(pended))->Some_0 == crate::apic::halt::spec::pended(pre, nmi));
        reveal(spec::latched_as);
        assert(spec::latched_as(taken, pre, nmi, pic, latched));
    }
    if refused {
        let tracked last = instance.borrow().observe(&clock);
        handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
        return (None, false, Tracked((found, before, last)), Ghost(latched));
    }
    // The record that the latches give passed the checks: the run page's NMI pends, and the latches
    // apply to the APIC side.

    if nmi {
        let ghost pre = view_of(Some(l))->Some_0;
        l.nmi = true;
        l.events = Ghost(l.events@.insert(Event { source: IrqSource::Vmm, vector: 2 }));
        proof {
            lemma_inserted_sourced(pre.events, nmi_event, vp.partition);
            lemma_vector_latches(pre.events, nmi_event);
            lemma_nmi_tied(pre, IrqSource::Vmm);
            lemma_tied_kept(read, l);
        }
    }
    proof {
        assert(l == pended);
    }
    let ghost apic = view_of(Some(l))->Some_0;
    proof {
        assert(apic == crate::apic::halt::spec::pended(view_of(Some(read))->Some_0, nmi));
    }
    l.apply_latches();
    proof {
        let p = vp.partition;
        assert forall|e: Event| #[trigger] l.events@.contains(e) implies pended.events@.contains(e)
            || crate::apic::from_child(e, p) by {}
        lemma_sourced(pended.events@, l.events@, p);
        host.latched(Latched { rec: taken, apic, pic, latched: *rec, applied: applied(apic) });
        l.vlapic.lemma_wf();
        lemma_latched(l);
    }
    let w = Waiting {
        redo: rec.redo,
        exception: rec.event0 & 1 == 1,
        state: rec.block.interruptibility(),
        debug: debug_pending(rec.block.reg(Reg::PendingDebug), rec.block.reg(Reg::Dr7)),
        window,
    };
    let ghost decided = view_of(Some(l))->Some_0;
    let d = match l.activity {
        Activity::Active => None,
        Activity::Halted => Some(decide(&l, w, pic)),
        Activity::WaitForSipi => Some(Halt::Sleep),
    };
    if let Some(Halt::Wake) = d {
        l.activity = Activity::Active;
    }
    proof {
        lemma_tied_view(l);
        assert(w == waiting(*rec, window));
        assert(spec::latch_holds(
            start,
            view_of(Some(read))->Some_0,
            view_of(Some(l))->Some_0,
            before.key() == found.key(),
            vp,
            nmi,
            w,
            pic,
            now,
            d,
        )) by {
            reveal(spec::latch_holds);
        }
    }
    let tracked last = instance.borrow().write(view_of(Some(l)), &mut clock, seal);
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    proof {
        if let Some(decision) = d {
            let decided = Decided {
                rec: *rec,
                apic: decided,
                activity: decided.activity,
                pic,
                window,
                decision,
            };
            lemma_decided(decided);
            host.decided(decided);
        }
    }
    // A processor's INIT flushes its TLBs: no CPU's translations are current for the VP now.
    if init_latched {
        rec.last_cpu = None;
    }
    (Some(d), init_latched, Tracked((found, before, last)), Ghost(latched))
}

/// Applies INIT to the stage B VP of record `rec` if `inits`, and then the SIPI of vector `starts`
/// if any (`signal::child`), and checks the record that they give, if they changed it, as
/// DispatchVp checks its state, with MSR rules `rules` (`super::invalid`). It returns whether the
/// record fails the checks, in which case it puts back what INIT and the SIPI replaced
/// (`signal::child::restore`), the record between INIT and the SIPI, and the record that they
/// give, which it checked, whose registers are hv-spec's for INIT and the SIPI
/// (`spec::latched_regs`) either way. The record comes to it passing them, so one that it keeps
/// passes them too (`super::spec::checks_fail`), and with no delivery to redo alongside a pending
/// exception event (`child::both_pending`), which INIT and the SIPI don't make, so the record that
/// they give has none either: INIT clears the delivery, and a SIPI keeps it and the event.
fn latch_record<P: Processor, M: Records<Record<P::Block>>>(
    cpu: &P,
    rec: &mut Record<P::Block>,
    inits: bool,
    starts: Option<u8>,
    rules: MsrRules,
) -> (r: Recorded<P::Block>)
    requires
        old(rec).areas::<M>(),
        xstate_ok(*old(rec)),
        !checks_fail(cpu, *old(rec), rules),
    ensures
        final(rec).areas::<M>(),
        kept(*old(rec), *final(rec)),
        r.0 == checks_fail(cpu, r.2@, rules),
        !r.0 ==> *final(rec) == r.2@,
        xstate_ok(*final(rec)),
        r.0 ==> {
            &&& forall|m: Loc|
                #![trigger at(*final(rec), m)]
                placed(m) ==> at(*final(rec), m) == at(*old(rec), m)
            &&& final(rec).redo_pic == old(rec).redo_pic
        },
        spec::latched_regs(*old(rec), r.1@, r.2@, inits, starts),
        kept(*old(rec), r.2@),
        both_pending(r.2@) ==> both_pending(*old(rec)),
{
    proof {
        reveal(spec::latched_regs);
    }
    let ghost taken = *rec;
    let ghost mut mid = *rec;
    if !inits && starts.is_none() {
        return (false, Ghost(mid), Ghost(taken));
    }
    let saved = save::<P::Block, M>(rec);
    if inits {
        let signature = signature::<P::Block, M>(rec);
        init::<P::Block, M>(rec, signature);
        proof {
            lemma_init_held(taken, *rec, signature as nat);
            // INIT clears the delivery to redo.
            lemma_init_name(42, 0, 0);
            assert(init_name(42) == name::PENDING_INTERRUPTION.0);
            assert(at(*rec, loc(init_name(42) as nat)) == 0);
            lemma_redo_some(rec.redo);
            assert(0u64 & 1 == 0) by (bit_vector);
        }
    }
    proof {
        mid = *rec;
    }
    if let Some(vector) = starts {
        start::<P::Block, M>(rec, vector);
        proof {
            lemma_start_held(mid, *rec, vector as nat);
            lemma_kept_trans(taken, mid, *rec);
            // A SIPI writes CS and RIP, which INIT writes too.
            lemma_start_names();
            assert forall|m: Loc|
                #![trigger at(*rec, m)]
                placed(m) && none_init(m, 0, INITS) implies at(*rec, m) == at(taken, m) by {
                assert(m != loc(init_name(19) as nat) && m != loc(init_name(16) as nat));
            }
            // and keeps the delivery to redo and the pending exception event.
            assert(at(*rec, Loc::Pending) == at(mid, Loc::Pending));
            assert(at(*rec, Loc::Event) == at(mid, Loc::Event));
            lemma_redo_some(mid.redo);
            lemma_redo_some(rec.redo);
        }
    }
    let ghost latched = *rec;
    proof {
        assert(!inits ==> mid == taken);
        assert(both_pending(latched) ==> both_pending(taken));
    }
    if invalid(cpu, rec, rules) {
        restore::<P::Block, M>(rec, &saved, Ghost(taken));
        return (true, Ghost(mid), Ghost(latched));
    }
    (false, Ghost(mid), Ghost(latched))
}

} // verus!
