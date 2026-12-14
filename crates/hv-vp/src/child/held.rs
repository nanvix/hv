// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The APIC bus that a dispatch checked, for its run (`HeldBus`), in a module of its own, so that
//! only `HeldBus::new`, which takes the claim on the bus's slot, builds one.

use vstd::prelude::*;

use hv_shootdown::partition::Kick;

use super::ApicBus;
use crate::directory::Records;
use crate::directory::slot::Claim;

verus! {

/// The APIC bus of a dispatch that holds the bus's slot (`ApicBus::holds`) and checked the bus well
/// formed (`ApicBus::wf`), for the run that it starts while it holds the slot: the run's steps take
/// the bus from it (`bus`), with no proof of their own that it's well formed. It doesn't borrow the
/// claim, from which the dispatch takes the VP's record for the run, so it mustn't outlive it.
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

    /// The bus, which is well formed.
    pub fn bus(&self) -> (b: &'b ApicBus<'a, R, M, K>)
        ensures
            *b == self@,
            b.wf(),
    {
        proof {
            use_type_invariant(self);
        }
        self.bus
    }
}

} // verus!
