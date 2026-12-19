// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Route the VMM's interrupt input page while the table owns the child's membership.

use hv_abi_verus::hypercall::{Status, status};
use hv_hypercall::page::Page;
use hv_spec::hypercall::Output;
use hv_spec::state::State;
use vstd::prelude::*;

use super::{
    AddressSpace, Iommu, Outcome, Partitions, Request, RootEpt, SetupDelivery, SetupInterrupts,
    Shootdown,
};
use crate::ports::interrupt::FinalizedInterrupts;
use crate::ports::interrupt::finalized::Scanned;

verus! {

pub enum Start<T> {
    Refused(Status),
    Setup { written: usize, post: Ghost<State>, answer: Ghost<Output> },
    /// The receivers have been visited. This is not a single-state completion or an ABI reply: the
    /// scan is a run of hv-spec's finalized call (`ports::interrupt::finalized::scanned`), which
    /// refreshed the views of the VPs that it held (`ports::interrupt::finalized::refreshed`).
    Scanned { partition: u16, request: Request, out: Outcome, scan: Ghost<T> },
}

impl<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: SetupInterrupts + FinalizedInterrupts,
> Partitions<A, S, E, I, V> {
    /// Keep the table borrow through selection and delivery. Only setup has a single-state
    /// reply; the finalized return needs the observations from this scan, which changes only the
    /// child's views: it refreshes the view of each VP that it held from what the hold left there,
    /// so that a VP that a triple fault shut down keeps the events that the call gave it, as
    /// hv-spec's `env::runs_settle` from the call's end needs (`env::shut_run`). The table then
    /// refines `pre` with the child's new views.
    pub fn start_virtual_interrupt(
        &mut self,
        input: &Page,
        reply: &mut Page,
        cpu: u64,
        pre: Ghost<State>,
    ) -> (r: Start<Scanned>)
        requires
            old(self).refines(pre@),
            pre@.cpus.contains_key(cpu as nat),
        ensures
            final(self).wf(),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            r is Refused ==> *final(self) == *old(self),
            r matches Start::Setup { post, .. } ==> final(self).refines(post@),
            r matches Start::Scanned { partition, request, out, scan } ==> {
                &&& old(self).scanned_interrupt(partition, request, scan@, out)
                &&& final(self).refreshed_interrupt(*old(self), pre@, partition, scan@)
            },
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
                let ghost before = *self;
                let (out, scan) = self.vps.scan_interrupt(partition, cpu, q);
                proof {
                    super::proofs::lemma_refreshed(before, *self, pre@, p as nat, scan@);
                }
                Start::Scanned { partition, request: q, out, scan }
            },
        }
    }
}

} // verus!
