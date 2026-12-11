// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Activity, Directory, MAX_VPS, Outcome, Pend, Receipt, Records, Visit};
use crate::directory::ipi::spec::bits;
use vstd::prelude::*;

verus! {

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
