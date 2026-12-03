// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the root's identity EPT: how mapping its runs one after the other comes to
//! `identity`.

use vstd::prelude::*;

use super::spec::*;
use super::{Caps, GPA_END, Run};
use hv_paging::ept::Attrs;
use hv_paging::table::Leaf;
use hv_paging::table::spec::{low, translates};

verus! {

/// An address below `GPA_END` is its own walked bits.
pub proof fn lemma_low(x: u64)
    ensures
        x < GPA_END ==> low(x) == x,
{
    assert(x < 0x1_0000_0000_0000u64 ==> x & 0xffff_ffff_ffff == x) by (bit_vector);
}

/// In a valid layout, run `c` ends before run `d` starts.
pub proof fn lemma_sorted(runs: Seq<Run>, max: u64, c: int, d: int)
    requires
        forall|k: int| 0 <= k < runs.len() ==> run_ok(#[trigger] runs[k], max),
        forall|k: int| 0 < k < runs.len() ==> sorted(runs[k - 1], #[trigger] runs[k]),
        0 <= c < d < runs.len(),
    ensures
        runs[c].start + size(runs[c].pages) <= runs[d].start,
    decreases d - c,
{
    assert(sorted(runs[c + 1 - 1], runs[c + 1]));
    if c + 1 < d {
        lemma_sorted(runs, max, c + 1, d);
        assert(run_ok(runs[c + 1], max));
    }
}

/// The walked bits of a run's frames are the frames' addresses.
pub proof fn lemma_run(r: Run, caps: Caps)
    requires
        caps_ok(caps),
        run_ok(r, max_phys(caps)),
    ensures
        low(r.start) == r.start,
        r.start + size(r.pages) <= GPA_END,
{
    let m = caps.maxphyaddr;
    assert(m < 48 ==> 1u64 << m <= 0x1_0000_0000_0000u64) by (bit_vector);
    lemma_low(r.start);
}

/// Before `build` maps run `k`, nothing maps its frames.
pub proof fn lemma_run_unmapped(
    view: spec_fn(u64) -> Option<Leaf<Attrs>>,
    runs: Seq<Run>,
    caps: Caps,
    k: int,
)
    requires
        valid(runs, caps),
        mapped(view, runs, k),
        0 <= k < runs.len(),
    ensures
        forall|x: u64| in_low(runs[k].start, runs[k].pages, x) ==> #[trigger] view(x) is None,
{
    assert forall|x: u64| in_low(runs[k].start, runs[k].pages, x) implies #[trigger] view(
        x,
    ) is None by {
        assert forall|c: int| 0 <= c < k implies !in_low(
            #[trigger] runs[c].start,
            runs[c].pages,
            x,
        ) by {
            lemma_sorted(runs, max_phys(caps), c, k);
            lemma_run(runs[c], caps);
            lemma_run(runs[k], caps);
        }
        assert(!covered(runs, k, x));
    }
}

/// Mapping run `k` onto its frames, and nothing else, extends `mapped` to it.
pub proof fn lemma_map_run(
    pre: spec_fn(u64) -> Option<Leaf<Attrs>>,
    post: spec_fn(u64) -> Option<Leaf<Attrs>>,
    runs: Seq<Run>,
    caps: Caps,
    k: int,
)
    requires
        valid(runs, caps),
        mapped(pre, runs, k),
        0 <= k < runs.len(),
        forall|x: u64|
            in_low(runs[k].start, runs[k].pages, x) ==> translates(
                #[trigger] post(x),
                x,
                runs[k].start + (low(x) - low(runs[k].start)),
                attrs(runs[k].memtype),
            ),
        forall|x: u64| !in_low(runs[k].start, runs[k].pages, x) ==> #[trigger] post(x) == pre(x),
    ensures
        mapped(post, runs, k + 1),
{
    assert forall|c: int, x: u64|
        0 <= c < k + 1 && in_low(runs[c].start, runs[c].pages, x) implies translates(
        #[trigger] post(x),
        x,
        runs[c].start + (low(x) - low(runs[c].start)),
        attrs((#[trigger] runs[c]).memtype),
    ) by {
        if c < k {
            lemma_sorted(runs, max_phys(caps), c, k);
            lemma_run(runs[c], caps);
            lemma_run(runs[k], caps);
        }
    }
    assert forall|x: u64| !covered(runs, k + 1, x) implies #[trigger] post(x) is None by {
        assert(!in_low(runs[k].start, runs[k].pages, x));
        assert(!covered(runs, k, x));
    }
}

/// Once `build` has mapped every run, the EPT is the identity on them.
pub proof fn lemma_identity(view: spec_fn(u64) -> Option<Leaf<Attrs>>, runs: Seq<Run>, caps: Caps)
    requires
        valid(runs, caps),
        mapped(view, runs, runs.len() as int),
    ensures
        identity(view, runs),
{
    assert forall|k: int, gpa: u64| 0 <= k < runs.len() && in_run(runs[k], gpa) implies translates(
        #[trigger] view(gpa),
        gpa,
        gpa as int,
        attrs((#[trigger] runs[k]).memtype),
    ) by {
        lemma_run(runs[k], caps);
        lemma_low(gpa);
    }
    assert forall|gpa: u64|
        gpa < GPA_END && (forall|k: int|
            0 <= k < runs.len() ==> !in_run(#[trigger] runs[k], gpa)) implies #[trigger] view(
        gpa,
    ) is None by {
        lemma_low(gpa);
        assert forall|c: int| 0 <= c < runs.len() implies !in_low(
            #[trigger] runs[c].start,
            runs[c].pages,
            gpa,
        ) by {
            lemma_run(runs[c], caps);
        }
        assert(!covered(runs, runs.len() as int, gpa));
    }
}

} // verus!
