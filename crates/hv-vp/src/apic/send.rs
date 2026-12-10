// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A sender's delivery to a stage B VP's APIC side (docs/architecture/vlapic.md, "IPIs and
//! kicks"): an interrupt or an NMI, through another VP's IPI or from the VMM, in one hold of the
//! receiver's lock, as one write of the receiver's APIC history. The sender reads where the
//! receiver runs, to kick its CPU, only once the hold ended (`directory::slot::Slot::deliver`), as
//! `apic`'s rule 2 has it.

use vstd::prelude::*;
use vstd::rwlock::RwLock;

#[cfg(verus_only)]
use hv_spec::exit::written_events;
use hv_spec::prim::VpRef;
#[cfg(verus_only)]
use hv_spec::state::Event;
use hv_vlapic::ipi::{Delivery, delivery_mode};

use super::history::LocalHistory;
#[cfg(verus_only)]
use super::view_of;
use super::{Activity, LocalCell, LocalPred};

#[cfg(verus_keep_ghost)]
pub(super) mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_keep_ghost)]
use spec::{arrival, decoded, observed, pends, takes_fixed};

verus! {

/// What a sender delivers to a stage B VP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pend {
    /// A fixed interrupt with `vector`, level-triggered if `level`: a fixed or lowest-priority
    /// IPI's, which is edge-triggered whatever its ICR says, or one that the VMM asserts.
    Fixed { vector: u8, level: bool },
    /// An NMI, through the APIC bus for an IPI, or directly from the VMM.
    Nmi,
}

/// Where a delivery came from. An IPI goes over the APIC bus; the VMM's NMI bypasses it.
#[derive(Clone, Copy)]
pub enum Sender {
    Ipi(Ghost<VpRef>),
    Vmm,
}

/// The fixed interrupt or NMI of an ICR write. INIT and SIPI use separate latches.
pub fn decode(icr: u64, x2apic: bool) -> (p: Option<Pend>)
    ensures
        p == decoded(icr, x2apic),
{
    match delivery_mode(icr, x2apic) {
        Some(Delivery::Fixed) | Some(Delivery::LowestPriority) => {
            proof {
                proofs::lemma_vector(icr);
            }
            Some(Pend::Fixed { vector: icr as u8, level: false })
        },
        Some(Delivery::Nmi) => Some(Pend::Nmi),
        _ => None,
    }
}

/// The entries of a stage B VP's APIC history that a delivery found and wrote (`pend`).
pub type Entries = (LocalHistory::history, LocalHistory::history);

/// Delivers `p` under the receiver's lock. Returns the activity observed at receipt, not at a
/// later read when the receiver may have halted or resumed. A missing side or dropped delivery
/// reports no activity and writes an unchanged history entry.
// Only ghost code reads `instance`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub fn pend(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    Ghost(vp): Ghost<VpRef>,
    sender: Sender,
    p: Pend,
) -> (r: (Option<Activity>, Tracked<Entries>))
    requires
        lock.pred().inst == instance@.id(),
        vp == lock.pred().vp,
        sender.valid(vp, p),
    ensures
        r.1@.0.instance_id() == instance@.id(),
        r.1@.1.instance_id() == instance@.id(),
        r.1@.1.key() == r.1@.0.key() + 1,
        r.1@.0.value() is None <==> r.1@.1.value() is None,
        observed(r.1@.0.value(), sender, p, r.0),
        r.0 is None ==> r.1@.1.value() == r.1@.0.value(),
        r.0 is Some ==> pends(
            r.1@.0.value()->Some_0,
            r.1@.1.value()->Some_0,
            vp,
            sender.source(),
            p,
        ),
{
    let (cell, handle) = lock.acquire_write();
    let LocalCell { local: held, clock: Tracked(mut clock) } = cell;
    let tracked found = instance.borrow().observe(&clock);
    let mut l = match held {
        Some(l) => l,
        None => {
            let tracked written = instance.borrow().write(None, &mut clock);
            handle.release_write(LocalCell { local: None, clock: Tracked(clock) });
            return (None, Tracked((found, written)));
        },
    };
    let ghost (first, before) = (l, view_of(Some(l))->Some_0);
    let ghost source = sender.source();
    let accepts = match p {
        Pend::Nmi => matches!(sender, Sender::Vmm) || l.vlapic.on_bus(),
        Pend::Fixed { vector, .. } => l.vlapic.on_bus() && (vector < 16
            || l.vlapic.registers().dest().enabled),
    };
    if !accepts {
        let tracked written = instance.borrow().write(view_of(Some(l)), &mut clock);
        handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
        return (None, Tracked((found, written)));
    }
    let activity = l.activity;
    match p {
        Pend::Fixed { vector, level } => {
            l.vlapic.assert_fixed(vector, level);
            l.events = Ghost(
                written_events(
                    arrival(l.events@, source, vector, takes_fixed(before)),
                    l.vlapic@.1,
                    vp,
                ),
            );
            proof {
                super::proofs::lemma_arrival_sourced(
                    before.events,
                    source,
                    vector,
                    takes_fixed(before),
                    l.vlapic@.1,
                    vp,
                );
                super::proofs::lemma_arrival_latches(
                    before.events,
                    source,
                    vector,
                    takes_fixed(before),
                    l.vlapic@.1,
                    vp,
                );
                proofs::lemma_fixed_tied(
                    before,
                    view_of(Some(l))->Some_0,
                    vp,
                    source,
                    vector,
                    level,
                    takes_fixed(before),
                );
            }
        },
        Pend::Nmi => {
            l.nmi = true;
            l.events = Ghost(l.events@.insert(Event { source, vector: 2 }));
            proof {
                super::proofs::lemma_inserted_sourced(
                    before.events,
                    Event { source, vector: 2 },
                    vp.partition,
                );
                super::proofs::lemma_vector_latches(before.events, Event { source, vector: 2 });
                proofs::lemma_nmi_tied(before, source);
            }
        },
    }
    let tracked written = instance.borrow().write(view_of(Some(l)), &mut clock);
    proof {
        super::proofs::lemma_tied_kept(first, l);
    }
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    (Some(activity), Tracked((found, written)))
}

} // verus!
