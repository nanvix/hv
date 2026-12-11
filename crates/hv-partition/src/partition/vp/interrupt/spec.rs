// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::hypercall::interrupt::proofs::flags;
use hv_spec::hypercall::{Call, Output, effect, output, valid};
use hv_spec::prim::PartitionId;
use hv_spec::state::State;
use vstd::prelude::*;

use super::{Request, SetupDelivery};
use crate::ports::interrupt::spec::bits;
use crate::ports::vps::MAX_VPS;

verus! {

/// A setup delivery implements the single-state call, and its executable bitmap names the
/// model's woken VPs. A finalized child has not yet taken any step of its call.
pub open spec fn setup_ran(
    pre: State,
    p: PartitionId,
    q: Request,
    route: SetupDelivery,
    post: State,
    answer: Output,
) -> bool {
    let call = Call::AssertVirtualInterrupt {
        partition: p,
        kind: q@.kind,
        level: q.level,
        logical: q.logical,
        destination: q.dest,
        vector: q.vector as nat,
    };
    match route {
        SetupDelivery::Finalized => pre.partitions[p].phase is Finalized && post == pre
            && answer is None,
        SetupDelivery::Invalid => pre.partitions[p].phase is Setup && !valid(pre, call) && post
            == pre && answer is None,
        SetupDelivery::Delivered(out) => {
            &&& valid(pre, call) && output(pre, call, answer)
            &&& answer is Interrupts
            &&& post == effect(pre, 0, call, answer, 0)
            &&& bits(out.wake) == flags(answer->wake, MAX_VPS as nat)
            &&& out.empty_destination == answer->empty_destination
        },
    }
}

} // verus!
