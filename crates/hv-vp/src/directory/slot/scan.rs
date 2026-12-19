// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP port's hold of one receiver of a finalized child's destination-based VMM interrupt
//! (AssertVirtualInterrupt, 0303h). It matches and delivers in one hold of the receiver's APIC
//! lock, as the directory's scan does (`Slot::deliver_to`, `apic::pin::pulse_at`), with the port's
//! mark and seal of the side, as `Slot::assert_addressed` takes them. So it also shows what the
//! port needs of each of its VPs: whether the slot holds an APIC side, which the port can't tell
//! otherwise, and that a side that the port sealed kept the mark, as one that it parked shut needs.

use vstd::prelude::*;

use hv_spec::prim::VpRef;
#[cfg(verus_only)]
use hv_spec::state::IrqSource;
use hv_vlapic::local::PinReceipt;
use hv_vlapic::vlapic::Destination;

use super::{Received, Records, Slot};
use crate::apic::LocalCell;
use crate::apic::history::LocalHistory;
#[cfg(verus_only)]
use crate::apic::history::{grown, keeps, marks};
use crate::apic::regs::Cached;
#[cfg(verus_only)]
use crate::apic::regs::spec::cached;
#[cfg(verus_only)]
use crate::apic::send::Sender;
use crate::apic::send::{Entries, Pend, Receipt};
#[cfg(verus_only)]
use crate::apic::view_of;
use crate::directory::interrupt::Route;
#[cfg(verus_only)]
use crate::directory::{MAX_VPS, spec::key};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

impl Route {
    /// What the route names its receivers by: an APIC bus destination, physical or logical, or the
    /// full APIC ID of the VPs whose pin it pulses.
    pub fn destination(self) -> (d: Destination)
        ensures
            d == spec::destination(self),
    {
        match self {
            Route::Bus { dest, logical: true, .. } => Destination::Logical(dest),
            Route::Bus { dest, .. } => Destination::Physical(dest),
            Route::Pin { dest, .. } => Destination::Pin(dest),
        }
    }
}

impl<R, M: Records<R>> Slot<R, M> {
    /// Holds this slot's VP, `vp`, as a receiver of the VMM's interrupt along `route`: matches the
    /// route's destination against the VP's APIC side, and delivers the interrupt, or pulses the
    /// pin, if it names the VP, all in one hold. Returns `None` for a slot that holds no side. With
    /// the port's `mark` and `seal` of the side, a side that the port sealed took only deliveries
    /// since the port marked it, so it kept the mark (`apic::history::LocalHistory::kept`). Only a
    /// taken receipt writes the side's history, and reads the runner to kick, after the hold. Each
    /// hold of a side, a miss included, marks the side with what it leaves there
    /// (`LocalHistory::clean`), and returns the side's cached deadline and CR8, as
    /// `assert_addressed` does, so that the port can refresh its view of the VP. Unlike that call, it
    /// leaves the side's dirty bit as it was. The lock needs the bit set only while the history's
    /// clock is dirty, which the mark clears, so a set bit is merely conservative, and clearing it
    /// would cost this proof a second derivation of the side's invariant (`apic::tied`).
    #[allow(unused_variables)]  // Plain builds erase the history, its mark and its seal.
    #[allow(clippy::type_complexity, reason = "the receipt and the side's cached values, with ghost state")]
    pub fn assert_at(
        &self,
        Ghost(vp): Ghost<VpRef>,
        route: Route,
        Tracked(mark): Tracked<&mut LocalHistory::mark>,
        Tracked(seal): Tracked<&Option<LocalHistory::sealed>>,
    ) -> (r: (
        Option<Receipt<Received>>,
        Option<Cached>,
        Tracked<Entries>,
        Ghost<Option<PinReceipt>>,
    ))
        requires
            key(vp.partition, vp.index) == self.key(),
            vp.index < MAX_VPS,
            spec::routed(route),
            old(mark).instance_id() == self.apic_id(),
            seal matches Some(t) ==> t.instance_id() == self.apic_id(),
        ensures
            spec::held(self.apic_id(), vp, route, r.0, r.2@, r.3@),
            spec::sourced_entries(r.2@, vp.partition),
            spec::formed(r.2@),
            (seal matches Some(t) && t.value()) ==> (r.2@.0.value() matches Some(b) && keeps(
                old(mark).value(),
                b,
            )),
            grown(r.2@.0.value(), r.2@.1.value()),
            r.2@.0.value() matches Some(b) ==> !(b.activity is Shutdown),
            final(mark).instance_id() == self.apic_id(),
            (r.1 is Some) == (r.0 is Some),
            r.0 is None ==> *final(mark) == *old(mark),
            r.2@.1.value() matches Some(a) ==> final(mark).value() == marks(a) && r.1 == Some(
                cached(a),
            ),
            r.0 matches Some(Receipt::Taken(d)) ==> d.runner matches Some(cpu) ==> cpu
                < self.cpus(),
    {
        let (lock, instance) = self.local();
        proof {
            assert(vp == lock.pred().vp);
        }
        let (cell, handle) = lock.acquire_write();
        let LocalCell { local: side, clock: Tracked(mut clock) } = cell;
        let tracked found = instance.borrow().observe(&clock);
        proof {
            if seal is Some && seal->Some_0.value() {
                instance.borrow().sealed_clean(&clock, seal.tracked_borrow());
                instance.borrow().kept(&clock, &*mark);
            }
        }
        let mut l = match side {
            Some(l) => l,
            None => {
                handle.release_write(LocalCell { local: None, clock: Tracked(clock) });
                return (None, None, Tracked((found, found)), Ghost(None));
            },
        };
        proof {
            proofs::lemma_formed(l);
        }
        if !l.vlapic.is_destination(route.destination()) {
            proof {
                instance.borrow().clean(&mut clock, &mut *mark);
            }
            let cached = l.cached();
            handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
            return (Some(Receipt::NotNamed), Some(cached), Tracked((found, found)), Ghost(None));
        }
        let ghost first = l;
        proof {
            crate::apic::proofs::lemma_tied_view(first);
        }
        let (took, actual) = match route {
            Route::Bus { pend: Pend::Fixed { vector, level }, .. } => (
                l.pend_fixed(vector, level, Ghost(vp), Ghost(Sender::Vmm)),
                Ghost(None),
            ),
            // The route's precondition leaves an NMI, which a matched receiver always takes.
            Route::Bus { .. } => {
                l.pend_nmi(Ghost(vp.partition), Ghost(IrqSource::Vmm));
                (Some(l.activity), Ghost(None))
            },
            Route::Pin { pin, .. } => {
                let (took, Ghost(signal)) = l.pulse(pin, Ghost(vp));
                proof {
                    crate::apic::history::proofs::lemma_pulsed_grown(
                        view_of(Some(first))->Some_0,
                        view_of(Some(l))->Some_0,
                        vp,
                        pin@,
                        signal,
                    );
                }
                (took, Ghost(Some(signal)))
            },
        };
        proof {
            if let Route::Bus { pend, .. } = route {
                if took is Some {
                    crate::apic::proofs::lemma_tied_view(l);
                    crate::apic::history::proofs::lemma_pends_grown(
                        view_of(Some(first))->Some_0,
                        view_of(Some(l))->Some_0,
                        vp,
                        IrqSource::Vmm,
                        pend,
                    );
                }
            }
        }
        let tracked last = if took is None {
            found
        } else {
            instance.borrow().grow(view_of(Some(l)), &mut clock)
        };
        proof {
            instance.borrow().clean(&mut clock, &mut *mark);
        }
        let cached = l.cached();
        handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
        let receipt = match took {
            Some(activity) => Receipt::Taken(activity),
            None => Receipt::Dropped,
        };
        (Some(self.with_runner(receipt)), Some(cached), Tracked((found, last)), actual)
    }
}

} // verus!
