// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Route the VMM's interrupt input page while the table owns the child's membership.

use hv_abi_verus::hypercall::{Status, status};
use hv_hypercall::page::Page;
use hv_spec::hypercall::Output;
use hv_spec::state::State;
use vstd::prelude::*;

use super::{
    AddressSpace, Iommu, Partitions, Request, RootEpt, SetupDelivery, SetupInterrupts, Shootdown,
};

verus! {

pub enum Start {
    Refused(Status),
    Setup { written: usize },
    Finalized { partition: u16, request: Request },
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: SetupInterrupts> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// Only setup has a delivery to write to the dispatcher's output buffer. A refusal or a
    /// handoff to the finalized scan leaves the entire buffer alone.
    pub fn start_virtual_interrupt(
        &mut self,
        input: &Page,
        reply: &mut Page,
        pre: Ghost<State>,
    ) -> (r: (Start, Ghost<State>, Ghost<Output>))
        requires
            old(self).refines(pre@),
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            !(r.0 is Setup) ==> *final(self) == *old(self),
            super::spec::started(pre@, input@, r.0, r.1@, r.2@),
            super::spec::wrote(r.0, r.2@, old(reply)@, final(reply)@),
    {
        proof {
            crate::partition::o1::call::lemma_kept_refl(*self);
        }
        let (p, q) = match Request::from_page(input) {
            Some(pq) => pq,
            None => return (Start::Refused(status::INVALID_PARAMETER), pre, Ghost(Output::None)),
        };
        if !q.valid() {
            return (Start::Refused(status::INVALID_PARAMETER), pre, Ghost(Output::None));
        }
        let i = match self.slot(p) {
            Some(i) => i,
            None => return (Start::Refused(status::INVALID_PARTITION_ID), pre, Ghost(Output::None)),
        };
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        if !self.child_at(i).apic {
            return (Start::Refused(status::FEATURE_UNAVAILABLE), pre, Ghost(Output::None));
        }
        let (route, post, answer) = self.try_setup_interrupt(p, q, pre);
        let start = match route {
            SetupDelivery::Invalid => Start::Refused(status::INVALID_PARAMETER),
            SetupDelivery::Delivered(out) => {
                let ghost before = reply@;
                let written = out.write_wake(reply);
                proof {
                    assert(reply@.skip(written as int) =~= before.skip(written as int));
                }
                Start::Setup { written }
            },
            SetupDelivery::Finalized => Start::Finalized { partition: i as u16, request: q },
        };
        (start, post, answer)
    }
}

} // verus!
