// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VMM pin pulse on one stage B APIC side. `Local::pulse` uses an exclusively owned side;
//! `pulse_at` matches and pulses a finalized receiver in one hold of its slot's APIC lock.

use vstd::prelude::*;
use vstd::rwlock::RwLock;

use hv_spec::prim::VpRef;
use hv_vlapic::local::{Pin, PinReceipt, Signal};
use hv_vlapic::vlapic::Destination;

use super::history::LocalHistory;
use super::send::{Entries, Receipt};
use super::{Activity, Local, LocalCell, LocalPred};
#[cfg(verus_only)]
use super::{sourced, tied, view_of};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

impl Local {
    /// Return the activity at a non-dropped receipt, including an INIT or an illegal fixed
    /// vector. ExtINT belongs to the VMM's PIC; a child has no SMI source.
    pub fn pulse(&mut self, pin: Pin, Ghost(vp): Ghost<VpRef>) -> (out: (
        Option<Activity>,
        Ghost<PinReceipt>,
    ))
        requires
            tied(*old(self)),
            sourced(old(self).events@, vp.partition),
        ensures
            tied(*final(self)),
            sourced(final(self).events@, vp.partition),
            final(self).dirty == old(self).dirty,
            ({
                let before = view_of(Some(*old(self)))->Some_0;
                let after = view_of(Some(*final(self)))->Some_0;
                let took = spec::outcome(before.apic, pin@, after.apic, out.1@);
                &&& spec::pulsed(before, after, vp, pin@, out.1@)
                &&& out.0 == if took.1 is Dropped {
                    None
                } else {
                    Some(old(self).activity)
                }
            }),
    {
        let ghost first = *self;
        let r = self.vlapic.pulse(pin);
        self.events = Ghost(spec::events(first.events@, vp, self.vlapic@.1, r));
        let activity = match r {
            PinReceipt::Fixed(_) => {
                proof {
                    proofs::lemma_fixed(first, *self, vp, pin@, r->Fixed_0);
                }
                Some(self.activity)
            },
            PinReceipt::Signal(Signal::Nmi) => {
                self.nmi = true;
                proof {
                    proofs::lemma_nmi(first, *self, vp);
                }
                Some(self.activity)
            },
            PinReceipt::Signal(Signal::Init) => {
                self.init = true;
                self.sipi = None;
                proof {
                    proofs::lemma_init(first, *self, vp);
                }
                Some(self.activity)
            },
            _ => None,
        };
        (activity, Ghost(r))
    }
}

/// Match the full physical pin ID, including when the APIC is off. A miss or a named drop
/// only observes the history; a taken pulse records the activity in this hold, even on a repeat.
pub fn pulse_at(
    lock: &RwLock<LocalCell, LocalPred>,
    _instance: Tracked<&LocalHistory::Instance>,
    dest: u64,
    pin: Pin,
) -> (r: (Receipt<Activity>, Tracked<Entries>, Ghost<Option<PinReceipt>>))
    requires
        lock.pred().inst == _instance@.id(),
    ensures
        spec::held(r.1@, _instance@.id(), lock.pred().vp, dest, pin@, r.0, r.2@),
{
    let (cell, handle) = lock.acquire_write();
    let LocalCell { local: held, clock: Tracked(mut clock) } = cell;
    let tracked first = _instance.borrow().observe(&clock);
    let named = match &held {
        Some(l) => l.vlapic.is_destination(Destination::Pin(dest)),
        None => false,
    };
    if !named {
        handle.release_write(LocalCell { local: held, clock: Tracked(clock) });
        return (Receipt::NotNamed, Tracked((first, first)), Ghost(None));
    }
    let mut l = held.unwrap();
    let ghost start = l;
    let (took, _actual) = l.pulse(pin, Ghost(lock.pred().vp));
    // A pulse only adds events, but a latched SIPI that an INIT drops: a `grow`.
    proof {
        super::proofs::lemma_tied_view(start);
        super::history::proofs::lemma_pulsed_grown(
            view_of(Some(start))->Some_0,
            view_of(Some(l))->Some_0,
            lock.pred().vp,
            pin@,
            _actual@,
        );
    }
    let tracked last = if took is None {
        first
    } else {
        _instance.borrow().grow(view_of(Some(l)), &mut clock)
    };
    handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
    let disposition = match took {
        Some(activity) => Receipt::Taken(activity),
        None => Receipt::Dropped,
    };
    (disposition, Tracked((first, last)), Ghost(Some(_actual@)))
}

} // verus!
