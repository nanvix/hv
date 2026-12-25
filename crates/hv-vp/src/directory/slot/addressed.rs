// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP port's AssertInterrupt, under the addressed slot's APIC lock.

use hv_spec::prim::VpRef;
use hv_spec::state::Receipt;
#[cfg(verus_only)]
use hv_spec::state::{IrqSource, Vp};
use vstd::prelude::*;

use super::{Records, Slot};
use crate::apic::LocalCell;
use crate::apic::history::LocalHistory;
#[cfg(verus_only)]
use crate::apic::history::{grows, keeps, marks};
use crate::apic::regs::Cached;
#[cfg(verus_only)]
use crate::apic::regs::spec::cached;
use crate::apic::send::Entries;
#[cfg(verus_only)]
use crate::apic::send::Sender;
#[cfg(verus_only)]
use crate::apic::{sourced, view_of};
#[cfg(verus_only)]
use crate::directory::{MAX_VPS, spec::key};

#[cfg(verus_keep_ghost)]
pub(in crate::directory) mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// What the port takes from a present side, including one that dropped the interrupt.
pub struct AddressedReceipt {
    pub cached: Cached,
    pub was_dirty: bool,
    /// Runner observed after releasing the APIC hold, and only on acceptance.
    pub runner: Option<u64>,
    pub receipt: Ghost<Receipt>,
}

impl<R, M: Records<R>> Slot<R, M> {
    /// Only the port owns `mark`. Record the delivery and mark its result before releasing the
    /// side, even on a named drop. An absent side has neither a receipt nor a mark update. The
    /// port's `seal` of the side, if it holds one, shows that a side that it sealed kept the mark;
    /// the port lacks it while a dispatch holds the slot, so the call never seals the side itself.
    #[allow(unused_variables)]  // Plain builds erase the history, its mark and its seal.
    pub fn assert_addressed(
        &self,
        Ghost(vp): Ghost<VpRef>,
        vector: u8,
        Tracked(mark): Tracked<&mut LocalHistory::mark>,
        Tracked(seal): Tracked<&Option<LocalHistory::sealed>>,
    ) -> (r: (Option<AddressedReceipt>, Tracked<Entries>))
        requires
            vector == 2 || vector >= 16,
            key(vp.partition, vp.index) == self.key(),
            vp.index < MAX_VPS,
            old(mark).instance_id() == self.apic_id(),
            seal matches Some(t) ==> t.instance_id() == self.apic_id(),
        ensures
            final(mark).instance_id() == self.apic_id(),
            r.1@.0.instance_id() == self.apic_id() && r.1@.1.instance_id() == self.apic_id(),
            (r.0 is Some) == (r.1@.0.value() is Some),
            r.0 is None ==> r.1@.1 == r.1@.0 && *final(mark) == *old(mark),
            r.0 matches Some(h) ==> {
                let (b, a) = (r.1@.0.value()->Some_0, r.1@.1.value()->Some_0);
                &&& r.1@.1.value() is Some
                &&& h.cached == cached(a)
                &&& h.runner matches Some(cpu) ==> cpu < self.cpus() && !(h.receipt@ is Dropped)
                &&& !(b.activity is Shutdown) && a.activity == b.activity
                &&& !h.was_dirty || (seal matches Some(t) && t.value()) ==> keeps(
                    old(mark).value(),
                    b,
                )
                &&& grows(b.events, a.events)
                &&& final(mark).value() == marks(a)
                &&& sourced(b.events, vp.partition) && sourced(a.events, vp.partition)
                &&& forall|v: Vp| #[trigger] spec::applied(v, vp, vector, b, a, h.receipt@)
                &&& if h.receipt@ is Dropped {
                    r.1@.1 == r.1@.0
                } else {
                    r.1@.1.key() == r.1@.0.key() + 1
                }
                &&& if vector == 2 {
                    h.receipt@ is Pend && spec::nmi(vp, b, a)
                } else {
                    spec::modeled(vp, vector, b, a, h.receipt@)
                }
            },
    {
        let (lock, instance) = self.local();
        proof {
            assert(vp == lock.pred().vp);
        }
        let (cell, handle) = lock.acquire_write();
        let LocalCell { local: side, clock: Tracked(mut clock) } = cell;
        let tracked found = instance.borrow().observe(&clock);
        let mut l = match side {
            Some(l) => l,
            None => {
                handle.release_write(LocalCell { local: None, clock: Tracked(clock) });
                return (None, Tracked((found, found)));
            },
        };
        let was_dirty = l.dirty;
        proof {
            crate::apic::proofs::lemma_tied_view(l);
            l.vlapic.lemma_wf();
            l.vlapic.lemma_ids();
            if seal is Some && seal->Some_0.value() {
                instance.borrow().sealed_clean(&clock, seal.tracked_borrow());
            }
            if !was_dirty || (seal is Some && seal->Some_0.value()) {
                instance.borrow().kept(&clock, &*mark);
            }
        }
        let ghost before = view_of(Some(l))->Some_0;
        let ghost receipt;
        let accepted = if vector == 2 {
            l.pend_nmi(Ghost(vp.partition), Ghost(IrqSource::Vmm));
            proof {
                proofs::lemma_nmi(vp, before, view_of(Some(l))->Some_0);
                receipt = Receipt::Pend;
            }
            true
        } else {
            let took = l.pend_fixed(vector, false, Ghost(vp), Ghost(Sender::Vmm));
            proof {
                receipt = proofs::lemma_fixed(vp, vector, before, view_of(Some(l))->Some_0, took);
            }
            took.is_some()
        };
        let ghost after = view_of(Some(l))->Some_0;
        proof {
            proofs::lemma_applied(vp, vector, before, after, receipt);
        }
        let tracked last = if receipt is Dropped {
            found
        } else {
            instance.borrow().grow(Some(after), &mut clock)
        };
        proof {
            instance.borrow().clean(&mut clock, &mut *mark);
        }
        l.dirty = false;
        let cached = l.cached();
        handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
        let runner = if accepted {
            self.runner()
        } else {
            None
        };
        (
            Some(AddressedReceipt { cached, was_dirty, runner, receipt: Ghost(receipt) }),
            Tracked((found, last)),
        )
    }
}

} // verus!
