// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::hypercall::InterruptRequest;
use hv_spec::hypercall::interrupt::{delivered, named, proofs::flags, receivers, results, woken};
use hv_spec::state::{Partition, Receipt, Vp};
use vstd::prelude::*;

use super::spec::{applied, received_at, visited};
use super::{Delivery, Receipts};
use crate::directory::{MAX_VPS, interrupt::Outcome, ipi::spec::bits};

verus! {

/// Outside lowest-priority arbitration, every named VP has a receipt, including named drops.
pub(super) proof fn lemma_all_named(part: Partition, q: InterruptRequest, took: Receipts)
    requires
        !(q.kind is LowestPriority),
        results(part, q.kind, q.vector, q.level, q.logical, q.dest, took),
    ensures
        took.dom() == named(part, q.kind, q.dest, q.logical),
{
    reveal(results);
    reveal(receivers);
}

pub(super) proof fn lemma_record(
    part: Partition,
    p: nat,
    took: Receipts,
    i: nat,
    t: (nat, Receipt),
    vps: Map<nat, Vp>,
    prev: Outcome,
    next: Map<nat, Vp>,
    out: Outcome,
)
    requires
        i < MAX_VPS,
        part.vps.contains_key(i),
        !took.contains_key(i),
        applied(part, p, took, vps, prev),
        next == vps.insert(i, received_at(part, p, i, t)),
        !out.empty_destination,
        bits(out.wake) == if part.vps[i].activity is Halted && !(t.1 is Dropped) {
            bits(prev.wake).update(i as int, true)
        } else {
            bits(prev.wake)
        },
    ensures
        applied(part, p, took.insert(i, t), next, out),
{
    let all = took.insert(i, t);
    assert(next.dom() =~= vps.dom());
    assert forall|j: nat| #[trigger] next.contains_key(j) implies next[j] == (if all.contains_key(
        j,
    ) {
        received_at(part, p, j, all[j])
    } else {
        part.vps[j]
    }) by {
        assert(vps.contains_key(j));
    }
    assert(all.contains_key(i));
    assert(bits(out.wake) =~= flags(woken(part, all), MAX_VPS as nat));
}

pub(super) proof fn lemma_finish(
    part: Partition,
    p: nat,
    msg: Delivery,
    dest: u64,
    logical: bool,
    end: nat,
    took: Receipts,
    vps: Map<nat, Vp>,
    out: Outcome,
)
    requires
        forall|j: nat| #[trigger] part.vps.contains_key(j) ==> j < end,
        visited(part, msg, dest, logical, end, took),
        applied(part, p, took, vps, out),
    ensures
        forall|vector: nat, level: bool|
            !(msg is Fixed) || (vector == msg.vector() && level == msg.level())
                ==> #[trigger] results(part, msg.kind(), vector, level, logical, dest, took),
        vps == delivered(part, p, took).vps,
{
    reveal(receivers);
    reveal(results);
    reveal(delivered);
    assert(took.dom() =~= named(part, msg.kind(), dest, logical));
    assert(vps =~= delivered(part, p, took).vps);
}

} // verus!
