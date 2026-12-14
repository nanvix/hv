// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Route the VMM's interrupt input page while the table owns the child's membership.

use hv_abi_verus::hypercall::{Status, status};
use hv_hypercall::page::Page;
use hv_shootdown::partition::Kick;
use hv_spec::hypercall::Output;
use hv_spec::state::State;
use vstd::prelude::*;

use super::{
    AddressSpace, Iommu, Outcome, Partitions, Request, RootEpt, SetupDelivery, SetupInterrupts,
    Shootdown,
};
use crate::ports::interrupt::FinalizedInterrupts;

verus! {

pub enum Start<T> {
    Refused(Status),
    Setup { written: usize, post: Ghost<State>, answer: Ghost<Output> },
    /// The receivers have been visited. This is not a single-state completion or an ABI reply.
    Scanned { partition: u16, request: Request, out: Outcome, trace: Ghost<T> },
}

impl<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: SetupInterrupts + FinalizedInterrupts,
> Partitions<A, S, E, I, V> {
    /// Keep the table borrow through selection and delivery. Only setup has a single-state
    /// reply; the finalized return needs the observations from this scan.
    pub fn start_virtual_interrupt<K: Kick>(
        &mut self,
        input: &Page,
        reply: &mut Page,
        cpu: u64,
        kicks: &K,
        pre: Ghost<State>,
    ) -> (r: Start<V::Trace>)
        requires
            old(self).refines(pre@),
            pre@.cpus.contains_key(cpu as nat),
        ensures
            final(self).wf(),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            !(r is Setup) ==> *final(self) == *old(self),
            r matches Start::Setup { post, .. } ==> final(self).refines(post@),
            r matches Start::Scanned { partition, request, out, trace }
                ==> final(self).observed_interrupt(partition, request, trace@, out),
            super::spec::started(pre@, input@, r),
            super::spec::wrote(r, old(reply)@, final(reply)@),
    {
        proof {
            crate::partition::o1::call::lemma_kept_refl(*self);
        }
        let (p, q) = match Request::from_page(input) {
            Some(pq) => pq,
            None => return Start::Refused(status::INVALID_PARAMETER),
        };
        if !q.valid() {
            return Start::Refused(status::INVALID_PARAMETER);
        }
        let i = match self.slot(p) {
            Some(i) => i,
            None => return Start::Refused(status::INVALID_PARTITION_ID),
        };
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        if !self.child_at(i).apic {
            return Start::Refused(status::FEATURE_UNAVAILABLE);
        }
        let (route, post, answer) = self.try_setup_interrupt(p, q, pre);
        match route {
            SetupDelivery::Invalid => Start::Refused(status::INVALID_PARAMETER),
            SetupDelivery::Delivered(out) => {
                let ghost before = reply@;
                let written = out.write_wake(reply);
                proof {
                    assert(reply@.skip(written as int) =~= before.skip(written as int));
                }
                Start::Setup { written, post, answer }
            },
            SetupDelivery::Finalized => {
                proof {
                    super::proofs::lemma_child(*self, pre@, p as nat);
                }
                let partition = i as u16;
                let (out, trace) = self.vps.scan_interrupt(partition, cpu, q, kicks);
                Start::Scanned { partition, request: q, out, trace }
            },
        }
    }
}

} // verus!
