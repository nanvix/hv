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
/// and of the run that it starts while it holds the slot. They take from it only the held slot's
/// side (`local`), the VP's index (`vp`), its stale mark (`take_stale`), its remote TLB flushes
/// (`flush`, `finish_flush`), and sends within the bus's partition (`send_ipi`), with no proof of
/// their own that it's well formed, and never the bus itself, whose fields are private: so verified
/// code can't point them at another slot's side, or another partition. It doesn't borrow the claim,
/// from which the dispatch takes the VP's record for the run, so it mustn't outlive it (#2301).
pub struct HeldBus<'b, 'a, R, M: Records<R>, K: Kick> {
    bus: &'b ApicBus<'a, R, M, K>,
}

impl<'b, 'a, R, M: Records<R>, K: Kick> HeldBus<'b, 'a, R, M, K> {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.bus.wf()
    }

    /// The bus.
    pub closed spec fn view(self) -> ApicBus<'a, R, M, K> {
        *self.bus
    }

    /// Bus `bus`, which is well formed, for the dispatch that holds its slot, with claim `claim`.
    pub fn new(bus: &'b ApicBus<'a, R, M, K>, Ghost(claim): Ghost<Claim<R, M>>) -> (h: Self)
        requires
            bus.wf(),
            bus.holds(claim),
        ensures
            h@ == *bus,
    {
        HeldBus { bus }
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

    /// The bus's VP's index in its partition.
    pub fn vp(&self) -> (r: u8)
        ensures
            r == self@.vp(),
    {
        self.bus.index()
    }

    /// Reads and clears the bus's VP's stale mark (`Directory::take_stale`): true if a remote TLB
    /// flush marked it since its last take.
    pub fn take_stale(&self) -> bool {
        proof {
            use_type_invariant(self);
        }
        self.bus.take_stale()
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

    /// Sends `icr`, a completed x2APIC ICR of the bus's VP, to the VPs of the bus's partition
    /// (`Directory::send_ipi`): the receivers that it woke, if any, and the send's trace.
    pub fn send_ipi(&self, icr: u64) -> (r: (Option<WakeSet>, Ghost<Trace>))
        ensures
            self@.directory().sent(self@.partition(), self@.vp(), icr, true, reported(r.0), r.1@),
            r.0 is Some <==> reported(r.0).contains(true),
    {
        proof {
            use_type_invariant(self);
        }
        self.bus.send_ipi(icr)
    }
}

} // verus!
