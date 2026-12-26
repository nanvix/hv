// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A sender's delivery to a stage B VP's APIC side (docs/architecture/vlapic.md, "IPIs and
//! kicks"): an interrupt or an NMI, through another VP's IPI or from the VMM, or an IPI's INIT or
//! SIPI, which latches for the receiver's next dispatch ("INIT and SIPI"), in one hold of the
//! receiver's lock. A destination-based VMM request matches in that hold; a miss or a named drop
//! only observes the receiver's history. The fixed-vector receiver (`Local::pend_fixed`) needs
//! only exclusive access to the side, not a slot. The slot reads where the receiver runs, to kick
//! its CPU, only once the hold ended (`directory::slot::Slot::deliver` and `deliver_to`).

use vstd::prelude::*;
use vstd::rwlock::RwLock;

#[cfg(verus_only)]
use hv_spec::env::latch;
#[cfg(verus_only)]
use hv_spec::exit::{INIT_SIGNAL, SIPI_SIGNAL, written_events};
use hv_spec::prim::VpRef;
#[cfg(verus_only)]
use hv_spec::state::Event;
use hv_spec::state::IrqSource;
use hv_vlapic::ipi::{Delivery, delivery_mode};
use hv_vlapic::vlapic::Destination;

use super::history::LocalHistory;
use super::{Activity, Local, LocalCell, LocalPred};
#[cfg(verus_only)]
use super::{from_child, sourced, tied, view_of};

#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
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
    /// An INIT, which latches until the receiver's next dispatch applies it (hv-spec's
    /// `env::latch`).
    Init,
    /// A SIPI with `vector`, which latches as an INIT does.
    Sipi { vector: u8 },
}

/// Where a delivery came from. A VP-addressed VMM NMI bypasses the APIC bus; a 0303h NMI must
/// first match a bus destination.
#[derive(Clone, Copy)]
pub enum Sender {
    Ipi(Ghost<VpRef>),
    Vmm,
}

/// One VP's contribution to a destination-based interrupt. A named drop is not an empty
/// destination; a taken receipt carries the activity observed in the delivery hold.
pub enum Receipt<A> {
    NotNamed,
    Dropped,
    Taken(A),
}

/// What each receiver of an ICR write takes (`spec::decoded`): a fixed or lowest-priority IPI's
/// interrupt, an NMI, an INIT, or a SIPI with the ICR's vector. An SMI and a reserved delivery
/// mode deliver nothing. Neither does an INIT level de-assert (level 0, trigger mode level), which
/// Linux sends right after each INIT: Pentium 4 and later processors send it as one more INIT,
/// which changes nothing at a CPU that an INIT has just reset, and hv ignores it, as KVM and Xen do
/// and as the root's ICR emulation has it (`icr::spec::init_deassert`).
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
        Some(Delivery::Init) => if icr & 0xc000 == 0x8000 {
            None
        } else {
            Some(Pend::Init)
        },
        Some(Delivery::StartUp) => {
            proof {
                proofs::lemma_vector(icr);
            }
            Some(Pend::Sipi { vector: icr as u8 })
        },
        _ => None,
    }
}

/// The APIC history at the start and end of the hold; the same entry for a read-only observation.
pub type Entries = (LocalHistory::history, LocalHistory::history);

impl Local {
    /// Deliver a fixed vector on the owned side, without a slot or history token. The result is
    /// the activity at acceptance, even if the vector already pends. A drop leaves the side alone.
    pub(crate) fn pend_fixed(
        &mut self,
        vector: u8,
        level: bool,
        Ghost(vp): Ghost<VpRef>,
        Ghost(sender): Ghost<Sender>,
    ) -> (r: Option<Activity>)
        requires
            tied(*old(self)),
            sourced(old(self).events@, vp.partition),
            sender.valid(vp, Pend::Fixed { vector, level }),
        ensures
            tied(*final(self)),
            sourced(final(self).events@, vp.partition),
            final(self).dirty == old(self).dirty,
            r is None ==> *final(self) == *old(self),
            r is Some ==> r == Some(old(self).activity),
            spec::owned_fixed(
                view_of(Some(*old(self)))->Some_0,
                view_of(Some(*final(self)))->Some_0,
                vp,
                sender,
                vector,
                level,
                r,
            ),
    {
        if !self.vlapic.on_bus() || (vector >= 16 && !self.vlapic.registers().dest().enabled) {
            return None;
        }
        let ghost first = *self;
        let ghost before = view_of(Some(first))->Some_0;
        let ghost source = sender.source();
        self.vlapic.assert_fixed(vector, level);
        self.events = Ghost(
            written_events(
                arrival(before.events, source, vector, takes_fixed(before)),
                self.vlapic@.1,
                vp,
            ),
        );
        proof {
            proofs::lemma_fixed_kept(first, *self, vp, source, vector, level);
        }
        Some(self.activity)
    }

    /// Pend an NMI on the owned side, whether it is in the setup record or under the slot lock.
    pub(crate) fn pend_nmi(&mut self, Ghost(p): Ghost<nat>, Ghost(source): Ghost<IrqSource>)
        requires
            tied(*old(self)),
            sourced(old(self).events@, p),
            from_child(Event { source, vector: 2 }, p),
        ensures
            tied(*final(self)),
            sourced(final(self).events@, p),
            *final(self) == (Local {
                nmi: true,
                events: Ghost(old(self).events@.insert(Event { source, vector: 2 })),
                ..*old(self)
            }),
    {
        let ghost first = *self;
        let ghost e = Event { source, vector: 2 };
        self.nmi = true;
        self.events = Ghost(self.events@.insert(e));
        proof {
            super::proofs::lemma_inserted_sourced(first.events@, e, p);
            super::proofs::lemma_vector_latches(first.events@, e);
            proofs::lemma_nmi_tied(view_of(Some(first))->Some_0, source);
            super::proofs::lemma_tied_kept(first, *self);
        }
    }
}

/// Delivers `p` under the receiver's lock. Returns the activity observed at receipt, not at a
/// later read when the receiver may have halted or resumed. A missing side or dropped delivery
/// reports no activity and writes an unchanged history entry.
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
        spec::found_wf(r.1@),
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
    let (receipt, entries) = pend_at(lock, instance, Ghost(vp), sender, p, None);
    match receipt {
        Receipt::Taken(activity) => (Some(activity), entries),
        _ => (None, entries),
    }
}

/// With a VMM bus destination, match and deliver in the same hold. A miss or a disabled
/// fixed-vector fallback only observes; it must not write or be retried under a later hold.
// Only ghost code reads `instance`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub(crate) fn pend_at(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    Ghost(vp): Ghost<VpRef>,
    sender: Sender,
    p: Pend,
    destination: Option<Destination>,
) -> (r: (Receipt<Activity>, Tracked<Entries>))
    requires
        lock.pred().inst == instance@.id(),
        vp == lock.pred().vp,
        sender.valid(vp, p),
        destination matches Some(d) ==> sender is Vmm && !(d is Pin) && (p matches Pend::Fixed {
            vector,
            ..
        } ==> vector >= 16),
    ensures
        spec::receipt(r.1@, instance@.id(), vp, sender, p, destination, r.0),
        spec::found_wf(r.1@),
{
    let (cell, handle) = lock.acquire_write();
    let LocalCell { local: held, clock: Tracked(mut clock) } = cell;
    let tracked found = instance.borrow().observe(&clock);
    proof {
        if held is Some {
            super::proofs::lemma_tied_view(held->Some_0);
            held->Some_0.vlapic.lemma_wf();
            held->Some_0.vlapic.lemma_ids();
        }
    }
    if let Some(d) = destination {
        let named = match &held {
            Some(l) => l.vlapic.is_destination(d),
            None => false,
        };
        if !named {
            handle.release_write(LocalCell { local: held, clock: Tracked(clock) });
            return (Receipt::NotNamed, Tracked((found, found)));
        }
    }
    let mut l = match held {
        Some(l) => l,
        None => {
            let tracked written = instance.borrow().grow(None, &mut clock);
            handle.release_write(LocalCell { local: None, clock: Tracked(clock) });
            return (Receipt::NotNamed, Tracked((found, written)));
        },
    };
    let ghost first = l;
    let ghost source = sender.source();
    let took = match p {
        Pend::Fixed { vector, level } => l.pend_fixed(vector, level, Ghost(vp), Ghost(sender)),
        Pend::Nmi => if matches!(sender, Sender::Vmm) || l.vlapic.on_bus() {
            l.pend_nmi(Ghost(vp.partition), Ghost(source));
            Some(l.activity)
        } else {
            None
        },
        // An INIT drops a latched SIPI, which it would overtake, and latches unless one is.
        Pend::Init => {
            l.events = Ghost(latch(l.events@, Event { source, vector: INIT_SIGNAL }));
            l.init = true;
            l.sipi = None;
            proof {
                proofs::lemma_init_latched(first, l, source, vp.partition);
            }
            Some(l.activity)
        },
        // A SIPI latches unless one is, which would have started the VP first.
        Pend::Sipi { vector } => {
            l.events = Ghost(
                latch(l.events@, Event { source, vector: SIPI_SIGNAL + vector as nat }),
            );
            if l.sipi.is_none() {
                l.sipi = Some(vector);
            }
            proof {
                proofs::lemma_sipi_latched(first, l, source, vector, vp.partition);
            }
            Some(l.activity)
        },
    };
    // A delivery only adds events, but a latched SIPI that an INIT drops: a `grow`.
    proof {
        if took is Some {
            super::history::proofs::lemma_pends_grown(
                view_of(Some(first))->Some_0,
                view_of(Some(l))->Some_0,
                vp,
                source,
                p,
            );
        }
    }
    let tracked written = if destination is Some && took is None {
        found
    } else {
        instance.borrow().grow(view_of(Some(l)), &mut clock)
    };
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    let receipt = match took {
        Some(activity) => Receipt::Taken(activity),
        None => Receipt::Dropped,
    };
    (receipt, Tracked((found, written)))
}

} // verus!
