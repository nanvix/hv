// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: the frame table's runs as the ranges that the identity domain leaves out.

use hv_mm::table::build::Range;
use hv_mm::table::scan::spec::{covers, sorted as runs_sorted};
use vstd::prelude::*;

use crate::boot::{Frames, kept, sorted};

verus! {

/// `keep`, range by range the frames of `runs`, which are nonempty, sorted, disjoint, and below
/// `bound`, is so too, and holds the frames that `runs` covers, all below `bound`.
pub proof fn lemma_frames_of(runs: Seq<Range>, keep: Seq<Frames>, bound: u64)
    requires
        runs_sorted(runs, bound as nat),
        keep.len() == runs.len(),
        forall|j: int|
            #![trigger keep[j]]
            0 <= j < keep.len() ==> keep[j].start == runs[j].start && keep[j].end == runs[j].end(),
    ensures
        sorted(keep, bound),
        forall|f: nat| #[trigger] kept(keep, f) <==> f < bound && covers(runs, f),
{
    assert forall|j: int, k: int|
        #![trigger keep[j], keep[k]]
        0 <= j < k < keep.len() implies keep[j].end <= keep[k].start by {
        assert(runs[j].end() <= runs[k].start);
    }
    assert forall|f: nat| #[trigger] kept(keep, f) <==> f < bound && covers(runs, f) by {
        if kept(keep, f) {
            let j = choose|j: int|
                #![trigger keep[j]]
                0 <= j < keep.len() && keep[j].start <= f < keep[j].end;
            assert(runs[j].start <= f < runs[j].end());
        }
        if covers(runs, f) {
            let i = choose|i: int|
                #![trigger runs[i]]
                0 <= i < runs.len() && runs[i].start <= f < runs[i].end();
            assert(keep[i].start <= f < keep[i].end);
        }
    }
}

} // verus!
