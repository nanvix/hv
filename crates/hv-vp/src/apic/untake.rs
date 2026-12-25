// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's take-back of an injection that an exit's handling displaces, for a stage B VP (hv-spec's
//! `Step::Untake`, docs/composition.md): the NMI or the vLAPIC's vector that hv took for an earlier
//! entry, which the VP never began to handle, pends again, in one hold of the VP's lock, as one
//! write of its APIC history. The PIC's vector goes back to the run page instead, never to the IRR.

use vstd::prelude::*;
use vstd::rwlock::RwLock;

use hv_spec::state::Event;
use hv_virt::event::Injection;

use super::history::LocalHistory;
#[cfg(verus_keep_ghost)]
use super::plan::spec::{tied_view, vlapic_regs_wf};
use super::send::Entries;
use super::{LocalCell, LocalPred};
#[cfg(verus_only)]
use super::{from_child, view_of};

#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_keep_ghost)]
use spec::{takes_back, untakes};

verus! {

/// Takes back injection `i`, an NMI or an external interrupt that model event `e` stands for, into
/// the APIC side and history that are `lock`'s and `instance`'s, in one hold of the lock
/// (`spec::untakes`), as hv-spec's `exit::untake` has it: `e` pends again, an NMI's as the VP's
/// pending NMI, and an interrupt's dispatch is undone (hv-vlapic's `undispatch`): its vector leaves
/// the ISR, and the IRR holds it again unless it's below 16, which no IRR flag stands for. An
/// external interrupt's vector 2 is the NMI's, as hv-spec numbers events. `e` comes from a source
/// that hv-spec permits at the VP (`super::from_child`). A slot that holds no APIC side keeps none,
/// and the write is a stutter. It returns the entries that the hold found and wrote. The side that
/// it found is tied, with a vLAPIC as hv-vlapic's always is (`vlapic_regs_wf`), so that hv-spec's
/// model of the VP reads it (`switch::stage_b::side::lemma_apic_of_b`).
// Only ghost code reads `instance`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub fn untake(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    Tracked(seal): Tracked<&LocalHistory::sealed>,
    Ghost(e): Ghost<Event>,
    i: Injection,
) -> (r: Tracked<Entries>)
    requires
        lock.pred().inst == instance@.id(),
        seal.instance_id() == instance@.id(),
        !seal.value(),
        takes_back(i, e),
        from_child(e, lock.pred().vp.partition),
    ensures
        r@.0.instance_id() == instance@.id(),
        r@.1.instance_id() == instance@.id(),
        r@.1.key() == r@.0.key() + 1,
        r@.0.value() is None <==> r@.1.value() is None,
        r@.0.value() is Some ==> r@.1.value()->Some_0 == untakes(r@.0.value()->Some_0, e),
        r@.0.value() matches Some(f) ==> tied_view(f) && vlapic_regs_wf(f),
{
    let (cell, handle) = lock.acquire_write();
    let LocalCell { local: held, clock: Tracked(mut clock) } = cell;
    let tracked found = instance.borrow().observe(&clock);
    let mut l = match held {
        Some(l) => l,
        None => {
            let tracked written = instance.borrow().write(None, &mut clock, seal);
            handle.release_write(LocalCell { local: None, clock: Tracked(clock) });
            return Tracked((found, written));
        },
    };
    l.dirty = true;
    let ghost (first, before) = (l, view_of(Some(l))->Some_0);
    proof {
        l.vlapic.lemma_wf();
        l.vlapic.lemma_ids();
    }
    match i {
        Injection::Interrupt { vector } if vector != 2 => l.vlapic.undispatch(vector),
        _ => l.nmi = true,
    }
    l.events = Ghost(l.events@.insert(e));
    proof {
        super::proofs::lemma_inserted_sourced(before.events, e, lock.pred().vp.partition);
        super::proofs::lemma_vector_latches(before.events, e);
        proofs::lemma_untake_tied(before, e);
    }
    let tracked written = instance.borrow().write(view_of(Some(l)), &mut clock, seal);
    proof {
        super::proofs::lemma_tied_kept(first, l);
    }
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    Tracked((found, written))
}

} // verus!
