// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::hypercall::status;
use hv_spec::abi::decode::event::virtual_interrupt;
use hv_spec::abi::encode::wake_set;
use hv_spec::abi::explain::vp_explains;
use hv_spec::hypercall::interrupt::proofs::flags;
use hv_spec::hypercall::{InterruptRequest, Output, effect, output, valid};
use hv_spec::prim::PartitionId;
use hv_spec::state::State;
use vstd::prelude::*;

use super::{SetupDelivery, input::Start};
use crate::ports::interrupt::spec::bits;
use crate::ports::vps::MAX_VPS;

verus! {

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

/// A finalized operand is a handoff, not a successful ABI return: it has not observed any VP.
pub open spec fn started(
    pre: State,
    page: Seq<u8>,
    start: Start,
    post: State,
    answer: Output,
) -> bool {
    match (virtual_interrupt(page), start) {
        (None, Start::Refused(st)) => st == status::INVALID_PARAMETER && post == pre
            && answer is None,
        (Some((p, q)), Start::Refused(st)) => {
            &&& !valid(pre, q.call(p))
            &&& vp_explains(pre, q.call(p), st.0 as nat)
            &&& post == pre && answer is None
        },
        (Some((p, q)), Start::Finalized { partition, request }) => {
            &&& partition == p && request@ == q
            &&& valid(pre, q.call(p)) && pre.partitions[p].phase is Finalized
            &&& post == pre && answer is None
        },
        (Some((p, q)), Start::Setup { .. }) => setup_completed(pre, p, q, post, answer),
        _ => false,
    }
}

pub open spec fn wrote(start: Start, answer: Output, before: Seq<u8>, after: Seq<u8>) -> bool {
    match start {
        Start::Setup { written } => {
            &&& answer is Interrupts
            &&& written == 32
            &&& after.take(written as int) == wake_set(answer->wake)
            &&& after.skip(written as int) == before.skip(written as int)
        },
        _ => after == before,
    }
}

} // verus!
