// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP port's fixed AssertInterrupt, under the addressed slot's APIC lock.

use hv_spec::prim::VpRef;
use hv_spec::state::Receipt;
use vstd::prelude::*;

use super::{Records, Slot};
use crate::apic::LocalCell;
use crate::apic::history::LocalHistory;
#[cfg(verus_only)]
use crate::apic::history::grows;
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
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// What the port takes from a present side, including one that dropped the interrupt.
pub struct FixedReceipt {
    pub cached: Cached,
    pub was_dirty: bool,
    pub receipt: Ghost<Receipt>,
}

impl<R, M: Records<R>> Slot<R, M> {
    /// Only the port owns `mark`. Record the delivery and mark its result before releasing the
    /// side, even on a named drop. An absent side has neither a receipt nor a mark update.
    #[allow(unused_variables)]  // Plain builds erase the history and its mark.
    pub fn assert_fixed(
        &self,
        Ghost(vp): Ghost<VpRef>,
        vector: u8,
        Tracked(mark): Tracked<&mut LocalHistory::mark>,
    ) -> (r: (Option<FixedReceipt>, Tracked<Entries>))
        requires
            vector >= 16,
            key(vp.partition, vp.index) == self.key(),
            vp.index < MAX_VPS,
            old(mark).instance_id() == self.apic_id(),
        ensures
            final(mark).instance_id() == self.apic_id(),
            r.1@.0.instance_id() == self.apic_id() && r.1@.1.instance_id() == self.apic_id(),
            (r.0 is Some) == (r.1@.0.value() is Some),
            r.0 is None ==> r.1@.1 == r.1@.0 && *final(mark) == *old(mark),
            r.0 matches Some(h) ==> {
                let (b, a) = (r.1@.0.value()->Some_0, r.1@.1.value()->Some_0);
                &&& r.1@.1.value() is Some
                &&& h.cached == cached(a)
                &&& !(b.activity is Shutdown) && a.activity == b.activity
                &&& !h.was_dirty ==> grows(old(mark).value(), b.events)
                &&& grows(b.events, a.events)
                &&& final(mark).value() == a.events
                &&& sourced(b.events, vp.partition) && sourced(a.events, vp.partition)
                &&& if h.receipt@ is Dropped {
                    r.1@.1 == r.1@.0
                } else {
                    r.1@.1.key() == r.1@.0.key() + 1
                }
                &&& spec::modeled(vp, vector, b, a, h.receipt@)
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
            if !was_dirty {
                instance.borrow().kept(&clock, &*mark);
            }
        }
        let ghost before = view_of(Some(l))->Some_0;
        let took = l.pend_fixed(vector, false, Ghost(vp), Ghost(Sender::Vmm));
        let ghost after = view_of(Some(l))->Some_0;
        let ghost receipt = proofs::lemma_fixed(vp, vector, before, after, took);
        let tracked last = if took is Some {
            instance.borrow().grow(Some(after), &mut clock)
        } else {
            found
        };
        proof {
            instance.borrow().clean(&mut clock, &mut *mark);
        }
        l.dirty = false;
        let cached = l.cached();
        handle.release_write(LocalCell { local: Some(l), clock: Tracked(clock) });
        (Some(FixedReceipt { cached, was_dirty, receipt: Ghost(receipt) }), Tracked((found, last)))
    }
}

} // verus!
