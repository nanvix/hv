// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::spec::{arbitrated, fallback};
use super::{Activity, Directory, MAX_VPS, Outcome, Pend, Receipt, Records, Trace, Visit};
use crate::directory::ipi::spec::bits;
use vstd::prelude::*;

verus! {

/// A later disabled candidate cannot replace the first; a taken receipt completes arbitration.
pub(super) proof fn lemma_candidate(visits: Seq<Visit>, first: Option<nat>, v: Visit)
    requires
        visits.len() < MAX_VPS,
        fallback(visits, first),
    ensures
        if v.result is Taken {
            arbitrated(Trace { visits: visits.push(v), receiver: Some(visits.len()) })
        } else {
            fallback(
                visits.push(v),
                if first is None && v.result is Dropped {
                    Some(visits.len())
                } else {
                    first
                },
            )
        },
{
    let next = visits.push(v);
    assert(next.last() == v);
    assert forall|j: int| 0 <= j < visits.len() implies #[trigger] next[j] == visits[j] by {}
}

/// Extending the prefix cannot undo a match or change a prior receiver's wake bit.
pub(super) proof fn lemma_visit<R, M: Records<R>>(
    d: &Directory<R, M>,
    p: u64,
    dest: u64,
    logical: bool,
    pend: Pend,
    visits: Seq<Visit>,
    v: Visit,
    before: Outcome,
    after: Outcome,
)
    requires
        visits.len() < MAX_VPS,
        d.bus_scan(p, dest, logical, pend, visits, before),
        d.bus_visit(p, dest, logical, pend, visits.len() as int, v),
        after.empty_destination == (before.empty_destination && v.result is NotNamed),
        bits(after.wake) == if v.result matches Receipt::Taken(Activity::Halted) {
            bits(before.wake).update(visits.len() as int, true)
        } else {
            bits(before.wake)
        },
    ensures
        d.bus_scan(p, dest, logical, pend, visits.push(v), after),
{
    let n = visits.len() as int;
    let next = visits.push(v);
    if !before.empty_destination {
        let i = choose|i: int| 0 <= i < n && !((#[trigger] visits[i]).result is NotNamed);
        assert(next[i] == visits[i]);
    }
    assert(next[n] == v);
    assert forall|i: int| 0 <= i < MAX_VPS implies #[trigger] bits(after.wake)[i] == (i < next.len()
        && next[i].result matches Receipt::Taken(Activity::Halted)) by {
        if i < n {
            assert(next[i] == visits[i]);
            assert(bits(before.wake)[i] == (visits[i].result matches Receipt::Taken(
                Activity::Halted,
            )));
        } else {
            assert(!bits(before.wake)[i]);
        }
    }
}

} // verus!
