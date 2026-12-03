// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the root's identity EPT: how mapping its runs one after the other comes to
//! `identity`.

use vstd::prelude::*;

use super::spec::*;
use super::{Caps, GPA_END, RootEpt, Run};
use hv_paging::ept::Attrs;
use hv_paging::mem::TableMem;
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

/// The root's EPT is well formed as `new` makes it, from `build`'s tables for `runs`.
pub proof fn lemma_new<M: TableMem>(ept: RootEpt<M>, runs: Seq<Run>, caps: Caps)
    requires
        valid(runs, caps),
        ept.table().wf(),
        ept.table().spec_levels() == 4,
        ept.table().spec_max_leaf() == max_leaf(caps),
        ept.table().spec_max_phys() == max_phys(caps),
        identity(ept.table()@, runs),
        ept.types() == run_types(runs),
        ept.hidden() == Set::<u64>::empty(),
    ensures
        ept.wf(),
{
    let types = run_types(runs);
    let max = max_phys(caps);
    let m = caps.maxphyaddr;
    assert(m < 48 ==> 1u64 << m <= 0x1_0000_0000_0000u64) by (bit_vector);
    assert forall|f: u64| #[trigger] types.contains_key(f) implies {
        &&& f % 0x1000 == 0
        &&& f + 0x1000 <= max
        &&& memtype_ok(types[f])
    } by {
        let k = choose|k: int| 0 <= k < runs.len() && in_run(#[trigger] runs[k], f);
        assert(run_ok(runs[k], max));
        lemma_page_in_run(runs[k], max, f);
    }
    assert forall|gpa: u64| gpa < GPA_END implies reaches(
        #[trigger] ept.table()@(gpa),
        types,
        Set::<u64>::empty(),
        gpa,
    ) by {
        lemma_reaches_new(ept.table()@, runs, caps, gpa);
    }
}

/// In a valid layout, a frame lies in one run at most.
proof fn lemma_one_run(runs: Seq<Run>, max: u64, f: u64, c: int, k: int)
    requires
        forall|j: int| 0 <= j < runs.len() ==> run_ok(#[trigger] runs[j], max),
        forall|j: int| 0 < j < runs.len() ==> sorted(runs[j - 1], #[trigger] runs[j]),
        0 <= c < runs.len(),
        0 <= k < runs.len(),
        in_run(runs[c], f),
        in_run(runs[k], f),
    ensures
        c == k,
{
    if c < k {
        lemma_sorted(runs, max, c, k);
    } else if k < c {
        lemma_sorted(runs, max, k, c);
    }
}

/// An address lies in a run exactly when its frame does, and the frame of an address in a run
/// ends by the run's end.
proof fn lemma_page_in_run(r: Run, max: u64, gpa: u64)
    requires
        run_ok(r, max),
    ensures
        page(gpa) % 0x1000 == 0,
        page(gpa) <= gpa < page(gpa) + 0x1000,
        in_run(r, gpa) <==> in_run(r, page(gpa)),
        in_run(r, gpa) ==> page(gpa) + 0x1000 <= r.start + size(r.pages),
{
    let (s, e) = (r.start as int, r.start + size(r.pages));
    assert(e % 0x1000 == 0) by (nonlinear_arith)
        requires
            s % 0x1000 == 0,
            e == s + r.pages * 0x1000,
    ;
}

/// What `new` makes of `build`'s tables reaches each address as the runs say.
proof fn lemma_reaches_new(
    view: spec_fn(u64) -> Option<Leaf<Attrs>>,
    runs: Seq<Run>,
    caps: Caps,
    gpa: u64,
)
    requires
        valid(runs, caps),
        identity(view, runs),
        gpa < GPA_END,
    ensures
        reaches(view(gpa), run_types(runs), Set::<u64>::empty(), gpa),
{
    let (f, types, max) = (page(gpa), run_types(runs), max_phys(caps));
    if exists|k: int| 0 <= k < runs.len() && in_run(#[trigger] runs[k], gpa) {
        let k = choose|k: int| 0 <= k < runs.len() && in_run(#[trigger] runs[k], gpa);
        assert(run_ok(runs[k], max));
        lemma_page_in_run(runs[k], max, gpa);
        assert(types.contains_key(f));
        let c = choose|c: int| 0 <= c < runs.len() && in_run(#[trigger] runs[c], f);
        lemma_one_run(runs, max, f, c, k);
        assert(types[f] == runs[k].memtype);
    } else {
        assert forall|k: int| 0 <= k < runs.len() implies !in_run(#[trigger] runs[k], f) by {
            assert(run_ok(runs[k], max));
            lemma_page_in_run(runs[k], max, gpa);
        }
        assert(!types.contains_key(f));
    }
}

} // verus!
