// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why the scan's runs are exactly an owner's frames, and its counts their number.

use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::prelude::*;

use super::spec::{count, covers, sorted};
use crate::table::build::Range;

verus! {

/// Frames `start..end` all have owner `v`: counting up to `end` the frames that `st` owns adds
/// all of them if `v` is `st`, and none otherwise.
pub(crate) proof fn lemma_count_run(
    m: Map<Frame, FrameState>,
    st: FrameState,
    v: FrameState,
    start: nat,
    end: nat,
)
    requires
        start <= end,
        forall|f: nat| start <= f < end ==> #[trigger] m[f] == v,
    ensures
        count(m, st, end) == count(m, st, start) + if v == st {
            (end - start) as nat
        } else {
            0
        },
    decreases end - start,
{
    if start < end {
        lemma_count_run(m, st, v, start, (end - 1) as nat);
        assert(m[(end - 1) as nat] == v);
    }
}

/// Owners that agree on the frames below `n` give them the same counts.
proof fn lemma_count_agree(
    a: Map<Frame, FrameState>,
    b: Map<Frame, FrameState>,
    st: FrameState,
    n: nat,
)
    requires
        forall|f: nat| f < n ==> #[trigger] a[f] == b[f],
    ensures
        count(a, st, n) == count(b, st, n),
    decreases n,
{
    if n > 0 {
        lemma_count_agree(a, b, st, (n - 1) as nat);
        assert(a[(n - 1) as nat] == b[(n - 1) as nat]);
    }
}

/// Giving frame `f`, below `n`, owner `v` changes how many frames below `n` that `st` owns by the
/// owner that `f` leaves and the one that it gets.
pub(crate) proof fn lemma_count_insert(
    m: Map<Frame, FrameState>,
    f: nat,
    v: FrameState,
    st: FrameState,
    n: nat,
)
    requires
        f < n,
    ensures
        count(m.insert(f, v), st, n) + (if m[f] == st {
            1nat
        } else {
            0nat
        }) == count(m, st, n) + (if v == st {
            1nat
        } else {
            0nat
        }),
    decreases n,
{
    let j = (n - 1) as nat;
    if f < j {
        lemma_count_insert(m, f, v, st, j);
        assert(m.insert(f, v)[j] == m[j]);
    } else {
        assert forall|g: nat| g < j implies #[trigger] m.insert(f, v)[g] == m[g] by {}
        lemma_count_agree(m.insert(f, v), m, st, j);
        assert(m.insert(f, v)[j] == v);
    }
}

/// At most every frame below `n` has a given owner.
pub(crate) proof fn lemma_count_bound(m: Map<Frame, FrameState>, st: FrameState, n: nat)
    ensures
        count(m, st, n) <= n,
    decreases n,
{
    if n > 0 {
        lemma_count_bound(m, st, (n - 1) as nat);
    }
}

/// One step of the scan: `run` starts where the runs so far end, and its frames all have the owner
/// of its first frame. Adding it when that owner is `owner` keeps the runs sorted, and exactly
/// `owner`'s frames up to the run's end.
pub(super) proof fn lemma_run(
    view: Map<Frame, FrameState>,
    owner: FrameState,
    before: Seq<Range>,
    after: Seq<Range>,
    run: Range,
    owned: bool,
)
    requires
        run.start < run.end(),
        sorted(before, run.start as nat),
        forall|f: nat| f < run.start ==> (view[f] == owner <==> covers(before, f)),
        forall|f: nat| run.start <= f < run.end() ==> #[trigger] view[f] == view[run.start as nat],
        owned == (view[run.start as nat] == owner),
        after == if owned {
            before.push(run)
        } else {
            before
        },
    ensures
        sorted(after, run.end()),
        forall|f: nat| f < run.end() ==> (view[f] == owner <==> covers(after, f)),
{
    assert forall|i: int| 0 <= i < before.len() implies #[trigger] after[i] == before[i] by {}
    if owned {
        assert(after[before.len() as int] == run);
    }
    assert forall|i: int| #![trigger after[i]] 0 <= i < after.len() implies after[i].start
        < after[i].end() <= run.end() by {
        if i < before.len() {
            assert(before[i].end() <= run.start);
        }
    }
    assert forall|i: int, j: int|
        #![trigger after[i], after[j]]
        0 <= i < j < after.len() implies after[i].end() <= after[j].start by {
        assert(before[i].end() <= run.start);
    }
    assert forall|f: nat| f < run.end() implies (view[f] == owner <==> covers(after, f)) by {
        if covers(after, f) {
            let i = choose|i: int|
                #![trigger after[i]]
                0 <= i < after.len() && after[i].start <= f < after[i].end();
            if i < before.len() {
                assert(before[i].end() <= run.start);
            }
        }
        if f < run.start {
            if covers(before, f) {
                let i = choose|i: int|
                    #![trigger before[i]]
                    0 <= i < before.len() && before[i].start <= f < before[i].end();
                assert(after[i] == before[i]);
            }
        } else {
            assert(view[f] == view[run.start as nat]);
            if !owned && covers(before, f) {
                let i = choose|i: int|
                    #![trigger before[i]]
                    0 <= i < before.len() && before[i].start <= f < before[i].end();
                assert(before[i].end() <= run.start);
            }
        }
    }
}

} // verus!
