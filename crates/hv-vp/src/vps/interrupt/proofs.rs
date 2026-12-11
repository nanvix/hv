// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::hypercall::InterruptKind::Nmi;
use hv_spec::hypercall::interrupt::{delivered, proofs::flags, receivers, results, woken};
use hv_spec::state::{Partition, Vp};
use vstd::prelude::*;

use super::Receipts;
use super::spec::{nmis, pended, prefix};
use crate::directory::{MAX_VPS, interrupt::Outcome, ipi::spec::bits};

verus! {

pub(super) proof fn lemma_visit(
    part: Partition,
    p: nat,
    took: Receipts,
    i: nat,
    vps: Map<nat, Vp>,
    prev: Outcome,
    next: Map<nat, Vp>,
    out: Outcome,
)
    requires
        i < MAX_VPS,
        took.dom() <= part.vps.dom(),
        prefix(part, p, took, i, vps, prev),
        next == if took.contains_key(i) {
            vps.insert(i, pended(part, p, i))
        } else {
            vps
        },
        out.empty_destination == (prev.empty_destination && !took.contains_key(i)),
        bits(out.wake) == if woken(part, took).contains(i) {
            bits(prev.wake).update(i as int, true)
        } else {
            bits(prev.wake)
        },
    ensures
        prefix(part, p, took, i + 1, next, out),
{
    assert(next.dom() =~= vps.dom());
    assert forall|j: nat| #[trigger] next.contains_key(j) implies next[j] == (if j <= i
        && took.contains_key(j) {
        pended(part, p, j)
    } else {
        part.vps[j]
    }) by {
        assert(vps.contains_key(j));
    }
    if !prev.empty_destination {
        let j = choose|j: nat| #[trigger] took.contains_key(j) && j < i;
        assert(j < i + 1);
    }
    assert forall|j: int| 0 <= j < MAX_VPS implies #[trigger] bits(out.wake)[j] == (j <= i && woken(
        part,
        took,
    ).contains(j as nat)) by {
        assert(bits(prev.wake)[j] == (j < i && woken(part, took).contains(j as nat)));
    }
}

pub(super) proof fn lemma_finish(
    part: Partition,
    p: nat,
    dest: u64,
    logical: bool,
    end: nat,
    vps: Map<nat, Vp>,
    out: Outcome,
)
    requires
        forall|j: nat| #[trigger] part.vps.contains_key(j) ==> j < end,
        prefix(part, p, nmis(part, dest, logical), end, vps, out),
    ensures
        forall|vector: nat, level: bool| #[trigger]
            results(part, Nmi, vector, level, logical, dest, nmis(part, dest, logical)),
        vps == delivered(part, p, nmis(part, dest, logical)).vps,
        bits(out.wake) == flags(woken(part, nmis(part, dest, logical)), MAX_VPS as nat),
        out.empty_destination == nmis(part, dest, logical).dom().is_empty(),
{
    let took = nmis(part, dest, logical);
    reveal(receivers);
    reveal(results);
    reveal(delivered);
    assert(vps =~= delivered(part, p, took).vps);
    assert(bits(out.wake) =~= flags(woken(part, took), MAX_VPS as nat));
    if out.empty_destination {
        assert(took.dom() =~= Set::<nat>::empty());
    }
}

} // verus!
