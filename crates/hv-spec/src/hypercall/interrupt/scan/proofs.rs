// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::super::proofs::lemma_least;
use super::super::{delivered, input_valid, least, lowest, named, receivers, results, woken};
use super::spec::wakes;
use super::{Hold, Request};
use crate::abi::apic::{apic_of, software_enabled, svr};
use crate::env::fixed_receipt;
use crate::prim::*;
use crate::state::*;

verus! {

/// The fallback's observation justifies a drop even if its VP changes state later. It is
/// neither a wake nor an empty destination. This needs no stability between holds.
pub proof fn lemma_fallback(
    q: Request,
    p: PartitionId,
    members: Set<VpIndex>,
    h: Map<VpIndex, Hold>,
    t: Map<VpIndex, (nat, Receipt)>,
    i: VpIndex,
)
    requires
        q.run(p, members, h, t),
        q.kind is LowestPriority,
        q.stop(h) is None,
        least(q.named(h)) == Some(i),
    ensures
        t.dom() == set![i],
        t[i] == (q.vector, Receipt::Dropped),
        h[i].after == h[i].before,
        wakes(h, t) == Set::<VpIndex>::empty(),
        !q.empty_destination(h),
{
    lemma_least(q.named(h));
    lemma_least(q.enabled(h));
    assert(!q.enabled(h).contains(i));
    assert(!software_enabled(h[i].before.regs));
    let s = svr(h[i].before.regs);
    assert((s & 0x100u32 == 0) == ((s as u64) & (1u64 << 8) == 0)) by (bit_vector);
    assert(!hv_hwspec::lapic::software_enabled(apic_of(h[i].before).ints));
    reveal(fixed_receipt);
    assert(t.contains_key(i));
    assert(16 <= q.vector as u8);
    assert(t[i].1 is Dropped);
    assert(wakes(h, t) =~= Set::<VpIndex>::empty());
}

/// On stable inputs an early stop cannot hide a better candidate: every lower index was
/// visited. With no enabled match the scan is complete, including the disabled fallback.
proof fn lemma_stable_receivers(q: Request, part: Partition, h: Map<VpIndex, Hold>)
    requires
        q.complete(part.vps.dom(), h),
        forall|i: VpIndex| #[trigger] h.contains_key(i) ==> h[i].before == part.vps[i],
    ensures
        q.receivers(h) == receivers(part, q.kind, q.dest, q.logical),
        q.receivers(h) <= h.dom(),
        q.empty_destination(h) == named(part, q.kind, q.dest, q.logical).is_empty(),
{
    reveal(receivers);
    let n = named(part, q.kind, q.dest, q.logical);
    let e = n.filter(|i: VpIndex| software_enabled(part.vps[i].regs));
    lemma_least(q.enabled(h));
    lemma_least(q.named(h));
    if let Some(w) = q.stop(h) {
        assert(e.contains(w));
        lemma_least(e);
        let v = least(e).unwrap();
        assert(v <= w);
        assert(h.contains_key(v));
        assert(q.enabled(h).contains(v));
        assert(lowest(part, n) == Some(w));
    } else {
        assert(q.named(h) =~= n);
        assert(q.enabled(h) =~= e);
    }
}

/// For any stable trace with the right coverage, exactly the single-state receipt maps are
/// allowed. This includes the early-stop case without demanding samples of the unvisited VPs.
pub proof fn lemma_stable_results(
    q: Request,
    part: Partition,
    h: Map<VpIndex, Hold>,
    t: Map<VpIndex, (nat, Receipt)>,
)
    requires
        q.complete(part.vps.dom(), h),
        forall|i: VpIndex| #[trigger] h.contains_key(i) ==> h[i].before == part.vps[i],
    ensures
        q.receipts(h, t) == results(part, q.kind, q.vector, q.level, q.logical, q.dest, t),
        q.receipts(h, t) ==> wakes(h, t) == woken(part, t),
        q.empty_destination(h) == named(part, q.kind, q.dest, q.logical).is_empty(),
{
    lemma_stable_receivers(q, part, h);
    reveal(results);
    if t.dom() == q.receivers(h) {
        assert forall|i: VpIndex| #[trigger] t.contains_key(i) implies h[i].before
            == part.vps[i] by {
            assert(h.contains_key(i));
        }
        assert(wakes(h, t) =~= woken(part, t));
    }
}

/// The same holds for the effects: each visited VP has the single-state post at release;
/// the call does not change any unvisited suffix.
pub proof fn lemma_stable_effect(
    q: Request,
    p: PartitionId,
    part: Partition,
    h: Map<VpIndex, Hold>,
    t: Map<VpIndex, (nat, Receipt)>,
)
    requires
        q.run(p, part.vps.dom(), h, t),
        forall|i: VpIndex| #[trigger] h.contains_key(i) ==> h[i].before == part.vps[i],
    ensures
        forall|i: VpIndex| #[trigger]
            part.vps.contains_key(i) ==> delivered(part, p, t).vps[i] == if h.contains_key(i) {
                h[i].after
            } else {
                part.vps[i]
            },
{
    lemma_stable_receivers(q, part, h);
    reveal(delivered);
}

/// Conversely, every valid single-state result has a stable trace. Construct only the prefix
/// through the first enabled match for lowest priority, not a fictional read of every VP.
pub proof fn lemma_stable_run(
    q: Request,
    p: PartitionId,
    part: Partition,
    t: Map<VpIndex, (nat, Receipt)>,
)
    requires
        input_valid(q.kind, q.logical, q.vector),
        results(part, q.kind, q.vector, q.level, q.logical, q.dest, t),
    ensures
        exists|h: Map<VpIndex, Hold>| #[trigger]
            q.run(p, part.vps.dom(), h, t) && forall|i: VpIndex| #[trigger]
                h.contains_key(i) ==> h[i].before == part.vps[i],
{
    let e = named(part, q.kind, q.dest, q.logical).filter(
        |i: VpIndex| software_enabled(part.vps[i].regs),
    );
    let stop = if q.kind is LowestPriority {
        least(e)
    } else {
        None
    };
    let members = part.vps.dom();
    let visited = match stop {
        Some(w) => members.filter(|i: VpIndex| i <= w),
        None => members,
    };
    let post = delivered(part, p, t);
    let h = Map::new(visited, |i: VpIndex| Hold { at: i, before: part.vps[i], after: post.vps[i] });
    if q.kind is LowestPriority {
        if let Some(w) = stop {
            lemma_least(e);
            assert(q.enabled(h).contains(w));
            lemma_least(q.enabled(h));
            let v = least(q.enabled(h)).unwrap();
            assert(e.contains(v));
            assert(v == w);
        } else {
            assert(q.enabled(h) =~= e);
        }
    }
    assert(q.stop(h) == stop);
    lemma_stable_results(q, part, h, t);
    reveal(delivered);
    assert(q.run(p, members, h, t));
}

} // verus!
