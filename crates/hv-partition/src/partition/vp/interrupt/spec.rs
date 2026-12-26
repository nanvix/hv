// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::hypercall::status;
use hv_spec::abi::decode::event::virtual_interrupt;
use hv_spec::abi::encode::wake_set;
use hv_spec::abi::explain::vp_explains;
use hv_spec::hypercall::interrupt::proofs::flags;
use hv_spec::hypercall::{InterruptRequest, Output, effect, output, valid};
use hv_spec::prim::PartitionId;
use hv_spec::state::{Partition, State};
use vstd::prelude::*;

use super::{AddressSpace, Iommu, Partitions, RootEpt, SetupDelivery, Shootdown, input::Start};
use crate::ports::Vps;
use crate::ports::interrupt::finalized::{Scanned, refreshed, scanned};
use crate::ports::interrupt::spec::{bits, framed};
use crate::ports::interrupt::{FinalizedInterrupts, Outcome, Request};
use crate::ports::vps::MAX_VPS;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: FinalizedInterrupts> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// The VP port's scan of child `p` for request `q`, `s`, with outcome `out`, in hv-spec's
    /// terms: a run of the finalized call over the child's VPs as their views show them
    /// (`ports::interrupt::finalized::scanned`).
    pub open(super) spec fn scanned_interrupt(
        &self,
        p: u16,
        q: Request,
        s: Scanned,
        out: Outcome,
    ) -> bool {
        scanned(self.vps.vps(p as nat), p as nat, q, s, out)
    }

    /// The table `self` is `old`, which refined `pre`, once the VP port's scan of child `p`, `s`,
    /// refreshed the views of the VPs that it held (`ports::interrupt::finalized::refreshed`): only
    /// the child's views changed (`ports::interrupt::spec::framed`), so the table refines `pre` with
    /// the child's new views.
    pub open(super) spec fn refreshed_interrupt(
        &self,
        old: Self,
        pre: State,
        p: u16,
        s: Scanned,
    ) -> bool {
        let n = p as nat;
        &&& *self == (Self { vps: self.vps, ..old })
        &&& framed(&old.vps, &self.vps, n)
        &&& refreshed(old.vps.vps(n), self.vps.vps(n), n, s)
        &&& self.refines(
            pre.with_partition(n, Partition { vps: self.vps.vps(n), ..pre.partitions[n] }),
        )
    }
}

pub open spec fn setup_completed(
    pre: State,
    p: PartitionId,
    q: InterruptRequest,
    post: State,
    answer: Output,
) -> bool {
    let call = q.call(p);
    &&& pre.partitions[p].phase is Setup
    &&& valid(pre, call) && output(pre, call, answer)
    &&& answer is Interrupts
    &&& post == effect(pre, 0, call, answer, 0)
}

/// A setup delivery implements the single-state call, and its executable bitmap names the
/// model's woken VPs. A finalized child has not yet taken any step of its call.
pub open spec fn setup_ran(
    pre: State,
    p: PartitionId,
    q: InterruptRequest,
    route: SetupDelivery,
    post: State,
    answer: Output,
) -> bool {
    let call = q.call(p);
    match route {
        SetupDelivery::Finalized => pre.partitions[p].phase is Finalized && post == pre
            && answer is None,
        SetupDelivery::Invalid => pre.partitions[p].phase is Setup && !valid(pre, call) && post
            == pre && answer is None,
        SetupDelivery::Delivered(out) => {
            &&& setup_completed(pre, p, q, post, answer)
            &&& bits(out.wake) == flags(answer->wake, MAX_VPS as nat)
            &&& out.empty_destination == answer->empty_destination
        },
    }
}

/// Only setup has a single post-state and call output. The finalized arm returns its scan.
pub open spec fn started<T>(pre: State, page: Seq<u8>, start: Start<T>) -> bool {
    match (virtual_interrupt(page), start) {
        (None, Start::Refused(st)) => st == status::INVALID_PARAMETER,
        (Some((p, q)), Start::Refused(st)) => {
            &&& !valid(pre, q.call(p))
            &&& vp_explains(pre, q.call(p), st.0 as nat)
        },
        (Some((p, q)), Start::Scanned { partition, request, .. }) => {
            &&& partition == p && request@ == q
            &&& valid(pre, q.call(p)) && pre.partitions[p].phase is Finalized
        },
        (Some((p, q)), Start::Setup { post, answer, .. }) => setup_completed(
            pre,
            p,
            q,
            post@,
            answer@,
        ),
        _ => false,
    }
}

pub open spec fn wrote<T>(start: Start<T>, before: Seq<u8>, after: Seq<u8>) -> bool {
    match start {
        Start::Setup { written, answer, .. } => {
            &&& answer@ is Interrupts
            &&& written == 32
            &&& after.take(written as int) == wake_set(answer@->wake)
            &&& after.skip(written as int) == before.skip(written as int)
        },
        _ => after == before,
    }
}

} // verus!
