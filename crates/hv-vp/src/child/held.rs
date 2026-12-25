// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The APIC bus that a dispatch checked, for its run (`HeldBus`), in a module of its own, so that
//! only `HeldBus::new`, which takes the claim on the bus's slot, builds one, and nothing but its
//! methods reads the bus.

use vstd::prelude::*;
use vstd::rwlock::RwLock;

use hv_abi_verus::vp::WakeSet;
use hv_shootdown::partition::Kick;

use super::ApicBus;
use crate::apic::history::LocalHistory;
use crate::apic::{LocalCell, LocalPred};
use crate::directory::ipi::Trace;
#[cfg(verus_keep_ghost)]
use crate::directory::ipi::spec::reported;
use crate::directory::slot::Claim;
use crate::directory::{Records, VP_WORDS};

verus! {

/// The APIC bus of a dispatch that holds the bus's slot (`ApicBus::holds`) and checked the bus well
/// formed (`ApicBus::wf`), for the holds of the VP's APIC side and the ICR sends of the dispatch
/// and of the run that it starts. They take from it only the held slot's side (`local`), with the
/// seal that the dispatch took from its claim, unsealed (`seal`), the VP's index (`vp`) and its
/// partition (`partition`), its stale mark (`take_stale`, `is_stale`), its flushes (`flush`,
/// `finish_flush`), and sends within the bus's partition (`send_ipi`), with no proof of their own
/// that it's well formed, and never the bus itself, whose fields are private: so verified code
/// can't point them at another slot's side, or another partition. It borrows the claim's seal, the
/// side's only one, rather than the claim, from which the dispatch takes the VP's record for the
/// run, so the one that `dispatch` builds can't outlive the claim. The slot parks the VP only with
/// the seal back in the claim (`Slot::park`), and parking one shut without it needs the side's mark
/// (`Slot::park_shut`), which `dispatch` never gets: `Slot::create` gives it to its caller, and its
/// only production caller is the VP port's CreateVp.
pub struct HeldBus<'b, 'a, R, M: Records<R>, K: Kick> {
    bus: &'b ApicBus<'a, R, M, K>,
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    seal: Tracked<&'b LocalHistory::sealed>,
}

impl<'b, 'a, R, M: Records<R>, K: Kick> HeldBus<'b, 'a, R, M, K> {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.bus.wf()
        &&& self.seal@.instance_id() == self.bus.directory().history_id(
            self.bus.partition() as nat,
            self.bus.vp() as nat,
        )
        &&& !self.seal@.value()
    }

    /// The bus.
    pub closed spec fn view(self) -> ApicBus<'a, R, M, K> {
        *self.bus
    }

    /// Entry `e`, if any, is of the history of the held slot's APIC side (`local`'s): one that a
    /// hold of the side by the dispatch, or by its run, found or wrote.
    pub open spec fn of_side(self, e: Option<LocalHistory::history>) -> bool {
        e matches Some(x) ==> x.instance_id() == self@.directory().history_id(
            self@.partition() as nat,
            self@.vp() as nat,
        )
    }

    /// Bus `bus`, which is well formed, for the dispatch that holds its slot, with claim `claim`,
    /// and the seal of the slot's APIC side, unsealed, which the dispatch took from the claim.
    pub fn new(
        bus: &'b ApicBus<'a, R, M, K>,
        Ghost(claim): Ghost<Claim<R, M>>,
        seal: Tracked<&'b LocalHistory::sealed>,
    ) -> (h: Self)
        requires
            bus.wf(),
            bus.holds(claim),
            seal@.instance_id() == bus.directory().history_id(
                bus.partition() as nat,
                bus.vp() as nat,
            ),
            !seal@.value(),
        ensures
            h@ == *bus,
    {
        HeldBus { bus, seal }
    }

    /// The APIC side of the held slot, the bus's VP's, and its history.
    pub fn local(&self) -> (r: (
        &'a RwLock<LocalCell, LocalPred>,
        Tracked<&'a LocalHistory::Instance>,
    ))
        ensures
            r.0.pred().inst == r.1@.id(),
            r.1@.id() == self@.directory().history_id(self@.partition() as nat, self@.vp() as nat),
    {
        proof {
            use_type_invariant(self);
        }
        self.bus.local()
    }

    /// The seal of the held slot's APIC side, unsealed, for the dispatch's writes of the side.
    pub fn seal(&self) -> (r: Tracked<&'b LocalHistory::sealed>)
        ensures
            r@.instance_id() == self@.directory().history_id(
                self@.partition() as nat,
                self@.vp() as nat,
            ),
            !r@.value(),
    {
        proof {
            use_type_invariant(self);
        }
        self.seal
    }

    /// The bus's VP's index in its partition.
    pub fn vp(&self) -> (r: u8)
        ensures
            r == self@.vp(),
    {
        self.bus.index()
    }

    /// The bus's partition, for the check before each of the VP's entries (`child::Host::refresh`).
    pub fn partition(&self) -> (r: u64)
        ensures
            r == self@.partition(),
    {
        self.bus.child()
    }

    /// Reads and clears the bus's VP's stale mark (`Directory::take_stale`): true if a remote TLB
    /// flush marked it since its last take.
    pub fn take_stale(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        self.bus.take_stale()
    }

    /// Whether the bus's VP has a stale mark (`Directory::is_stale`), which stays.
    pub fn is_stale(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        self.bus.is_stale()
    }

    /// Flushes the VPs of `targets` in the bus's partition, for the bus's VP (`Directory::flush`):
    /// marks them stale, and kicks each other target that another CPU runs out of that run. The
    /// VP ends its flush with `finish_flush`.
    pub fn flush(&self, targets: &[u64; VP_WORDS]) {
        proof {
            use_type_invariant(self);
        }
        self.bus.flush(targets)
    }

    /// Ends the bus's VP's flush (`Directory::finish_flush`): true if the VP drops its
    /// translations before it resumes.
    pub fn finish_flush(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        self.bus.finish_flush()
    }

    /// Sends `icr`, a completed ICR of the bus's VP, of its x2APIC interface if `x2apic` and of its
    /// xAPIC page otherwise, to the VPs of the bus's partition (`Directory::send_ipi`): the
    /// receivers that it woke, if any, and the send's trace. `last` takes the last entry of the VP's
    /// side that the send's holds found or wrote, if it held the side: the scan reads every VP's,
    /// and a delivery that names the sender writes its own.
    pub fn send_ipi(
        &self,
        icr: u64,
        x2apic: bool,
        last: &mut Tracked<Option<LocalHistory::history>>,
    ) -> (r: (Option<WakeSet>, Ghost<Trace>))
        requires
            self.of_side(old(last)@),
        ensures
            self@.directory().sent(self@.partition(), self@.vp(), icr, x2apic, reported(r.0), r.1@),
            r.0 is Some <==> reported(r.0).contains(true),
            self.of_side(final(last)@),
    {
        proof {
            use_type_invariant(self);
        }
        let (wake, trace, Tracked(own)) = self.bus.send_ipi(icr, x2apic);
        let Tracked(before) = *last;
        let tracked next = if own is Some {
            own
        } else {
            before
        };
        *last = Tracked(next);
        (wake, trace)
    }
}

} // verus!
