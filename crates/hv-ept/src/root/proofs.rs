// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the root's identity tables: how mapping its runs one after the other comes to
//! `identity`, and its aliases after them to `aliased`.

use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_sub_mod_noop};
use vstd::prelude::*;

use hv_hwspec::table::table_index;

use super::spec::*;
use super::{Alias, Caps, GPA_END, Root, Run};
use crate::child::MAX_GFN;
use crate::child::proofs::lemma_gpa;
use crate::child::spec::{old_or_new_pages, page_of, translations};
use hv_paging::format::{MAX_PHYS, page_size};
use hv_paging::mem::TableMem;
use hv_paging::nested::{MemType, Nested, Rights};
use hv_paging::table::Leaf;
use hv_paging::table::spec::{disciplined, growing, low, same_page, steps, translates, walk};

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
pub proof fn lemma_run_unmapped<F: Nested>(
    view: spec_fn(u64) -> Option<Leaf<F::Attrs>>,
    runs: Seq<Run>,
    caps: Caps,
    k: int,
)
    requires
        valid(runs, caps),
        mapped::<F>(view, runs, k),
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
pub proof fn lemma_map_run<F: Nested>(
    pre: spec_fn(u64) -> Option<Leaf<F::Attrs>>,
    post: spec_fn(u64) -> Option<Leaf<F::Attrs>>,
    runs: Seq<Run>,
    caps: Caps,
    k: int,
)
    requires
        valid(runs, caps),
        mapped::<F>(pre, runs, k),
        0 <= k < runs.len(),
        forall|x: u64|
            in_low(runs[k].start, runs[k].pages, x) ==> translates(
                #[trigger] post(x),
                x,
                runs[k].start + (low(x) - low(runs[k].start)),
                attrs::<F>(runs[k].memtype),
            ),
        forall|x: u64| !in_low(runs[k].start, runs[k].pages, x) ==> #[trigger] post(x) == pre(x),
    ensures
        mapped::<F>(post, runs, k + 1),
{
    assert forall|c: int, x: u64|
        0 <= c < k + 1 && in_low(runs[c].start, runs[c].pages, x) implies translates(
        #[trigger] post(x),
        x,
        runs[c].start + (low(x) - low(runs[c].start)),
        attrs::<F>((#[trigger] runs[c]).memtype),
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

/// Once `build` has mapped every run, the tables are the identity on them.
pub proof fn lemma_identity<F: Nested>(
    view: spec_fn(u64) -> Option<Leaf<F::Attrs>>,
    runs: Seq<Run>,
    caps: Caps,
)
    requires
        valid(runs, caps),
        mapped::<F>(view, runs, runs.len() as int),
    ensures
        identity::<F>(view, runs),
{
    assert forall|k: int, gpa: u64| 0 <= k < runs.len() && in_run(runs[k], gpa) implies translates(
        #[trigger] view(gpa),
        gpa,
        gpa as int,
        attrs::<F>((#[trigger] runs[k]).memtype),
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

/// Below `GPA_END`, an address lies in the 4 KiB page at `frame` exactly when its walk selects
/// the same entry as `frame`'s at every level.
pub proof fn lemma_same_frame(gpa: u64, frame: u64)
    requires
        frame % 0x1000 == 0,
        frame < GPA_END,
        gpa < GPA_END,
    ensures
        same_page(gpa, frame, 1, 4) <==> page(gpa) == frame,
{
    let (i1, i2, i3, i4) = (
        table_index(gpa, 1) == table_index(frame, 1),
        table_index(gpa, 2) == table_index(frame, 2),
        table_index(gpa, 3) == table_index(frame, 3),
        table_index(gpa, 4) == table_index(frame, 4),
    );
    assert((i1 && i2 && i3 && i4) == (gpa / 0x1000 == frame / 0x1000)) by (bit_vector)
        requires
            i1 == ((gpa >> 12u64) & 0x1ff == (frame >> 12u64) & 0x1ff),
            i2 == ((gpa >> 21u64) & 0x1ff == (frame >> 21u64) & 0x1ff),
            i3 == ((gpa >> 30u64) & 0x1ff == (frame >> 30u64) & 0x1ff),
            i4 == ((gpa >> 39u64) & 0x1ff == (frame >> 39u64) & 0x1ff),
            gpa < 0x1_0000_0000_0000,
            frame < 0x1_0000_0000_0000,
    ;
    if i1 && i2 && i3 && i4 {
        assert forall|l: nat| 1 <= l <= 4 implies #[trigger] table_index(gpa, l) == table_index(
            frame,
            l,
        ) by {
            assert(l == 1 || l == 2 || l == 3 || l == 4);
        }
    }
    if same_page(gpa, frame, 1, 4) {
        assert(table_index(gpa, 1) == table_index(frame, 1));
        assert(table_index(gpa, 2) == table_index(frame, 2));
        assert(table_index(gpa, 3) == table_index(frame, 3));
        assert(table_index(gpa, 4) == table_index(frame, 4));
    }
}

/// Below `GPA_END`, an address in the page at `level` that holds `va` is at the same distance
/// from the page's start.
pub proof fn lemma_same_large_page(gpa: u64, va: u64, level: nat)
    requires
        2 <= level <= 3,
        same_page(gpa, va, level, 4),
        gpa < GPA_END,
        va < GPA_END,
    ensures
        gpa - gpa as nat % page_size(level) == va - va as nat % page_size(level),
{
    assert(table_index(gpa, 3) == table_index(va, 3));
    assert(table_index(gpa, 4) == table_index(va, 4));
    if level == 2 {
        assert(table_index(gpa, 2) == table_index(va, 2));
        assert(gpa / 0x20_0000 == va / 0x20_0000) by (bit_vector)
            requires
                (gpa >> 21u64) & 0x1ff == (va >> 21u64) & 0x1ff,
                (gpa >> 30u64) & 0x1ff == (va >> 30u64) & 0x1ff,
                (gpa >> 39u64) & 0x1ff == (va >> 39u64) & 0x1ff,
                gpa < 0x1_0000_0000_0000,
                va < 0x1_0000_0000_0000,
        ;
    } else {
        assert(gpa / 0x4000_0000 == va / 0x4000_0000) by (bit_vector)
            requires
                (gpa >> 30u64) & 0x1ff == (va >> 30u64) & 0x1ff,
                (gpa >> 39u64) & 0x1ff == (va >> 39u64) & 0x1ff,
                gpa < 0x1_0000_0000_0000,
                va < 0x1_0000_0000_0000,
        ;
    }
}

/// The offset of an address in a page at `level` is its index one level down, in pages of that
/// level, plus its offset in the page there.
pub proof fn lemma_split_offset(v: u64, level: nat)
    requires
        2 <= level <= 3,
    ensures
        v as nat % page_size(level) == table_index(v, (level - 1) as nat) * page_size(
            (level - 1) as nat,
        ) + v as nat % page_size((level - 1) as nat),
{
    if level == 2 {
        assert(v % 0x20_0000 == add(mul((v >> 12u64) & 0x1ff, 0x1000), v % 0x1000)) by (bit_vector);
        assert((v >> 12u64) & 0x1ff < 512) by (bit_vector);
    } else {
        assert(v % 0x4000_0000 == add(mul((v >> 21u64) & 0x1ff, 0x20_0000), v % 0x20_0000))
            by (bit_vector);
        assert((v >> 21u64) & 0x1ff < 512) by (bit_vector);
    }
}

/// The frames that the root reaches are in the tables, below `GPA_END`.
pub proof fn lemma_visible<F: Nested, M: TableMem>(ept: Root<F, M>, frame: u64)
    requires
        ept.wf(),
        ept.types().contains_key(frame),
        !ept.hidden().contains(frame),
    ensures
        frame < GPA_END,
        ept.table()@(frame) is Some,
{
    assert(frame % 0x1000 == 0);
    assert(reaches::<F>(ept.table()@(frame), ept.types(), ept.hidden(), ept.aliases(), frame));
}

/// A hidden frame can come back: it's aligned, below `max_phys`, and it has its slot.
pub proof fn lemma_hidden<F: Nested, M: TableMem>(ept: Root<F, M>, frame: u64)
    requires
        ept.wf(),
        ept.hidden().contains(frame),
    ensures
        frame % 0x1000 == 0,
        frame + 0x1000 <= ept.table().spec_max_phys(),
        frame + 0x1000 <= GPA_END,
        ept.table().slot(frame as u64, 1),
        1 <= ept.table().spec_max_leaf(),
{
    assert(ept.types().contains_key(frame));
}

/// `build`'s tables for `runs` are `aliased`, with none of `aliases` mapped yet.
pub proof fn lemma_aliased_start<F: Nested>(
    view: spec_fn(u64) -> Option<Leaf<F::Attrs>>,
    runs: Seq<Run>,
    aliases: Seq<Alias>,
)
    requires
        identity::<F>(view, runs),
    ensures
        aliased::<F>(view, runs, aliases, 0),
{
}

/// Alias `i` of `aliases` that `aliases_ok` accepts fits a 4 KiB page of the root's tables.
pub proof fn lemma_alias_fits(runs: Seq<Run>, aliases: Seq<Alias>, caps: Caps, i: int)
    requires
        valid(runs, caps),
        aliases_ok(aliases, runs, caps),
        0 <= i < aliases.len(),
    ensures
        alias_ok(aliases[i], runs, max_phys(caps)),
        max_phys(caps) <= GPA_END,
        aliases[i].target < MAX_PHYS,
        page_size(1) == 0x1000,
{
    let m = caps.maxphyaddr;
    assert(m < 48 ==> 1u64 << m <= 0x1_0000_0000_0000u64) by (bit_vector);
}

/// The alias of `aliases`, which `aliases_ok` accepts, whose page `alias_map` names is the `j`th:
/// no other has its page.
proof fn lemma_alias_index(aliases: Seq<Alias>, runs: Seq<Run>, caps: Caps, j: int)
    requires
        aliases_ok(aliases, runs, caps),
        0 <= j < aliases.len(),
    ensures
        alias_map(aliases).contains_key(aliases[j].page),
        alias_map(aliases)[aliases[j].page] == aliases[j].target,
{
    let p = aliases[j].page;
    let i = choose|i: int| 0 <= i < aliases.len() && #[trigger] aliases[i].page == p;
    if i < j {
        assert(aliases[i].page != aliases[j].page);
    } else if j < i {
        assert(aliases[j].page != aliases[i].page);
    }
}

/// Mapping alias `i`'s page onto its target, as a 4 KiB page readable only, and nothing else,
/// extends `aliased` to it.
pub proof fn lemma_map_alias<F: Nested>(
    pre: spec_fn(u64) -> Option<Leaf<F::Attrs>>,
    post: spec_fn(u64) -> Option<Leaf<F::Attrs>>,
    runs: Seq<Run>,
    aliases: Seq<Alias>,
    caps: Caps,
    i: int,
)
    requires
        valid(runs, caps),
        aliases_ok(aliases, runs, caps),
        aliased::<F>(pre, runs, aliases, i),
        0 <= i < aliases.len(),
        forall|v: u64| #[trigger]
            post(v) == if same_page(v, aliases[i].page, 1, 4) {
                Some(Leaf { addr: aliases[i].target, level: 1, attrs: alias_attrs::<F>() })
            } else {
                pre(v)
            },
    ensures
        aliased::<F>(post, runs, aliases, i + 1),
{
    let (a, max) = (aliases[i], max_phys(caps));
    lemma_alias_fits(runs, aliases, caps, i);
    assert forall|k: int, gpa: u64|
        #![trigger runs[k], post(gpa)]
        0 <= k < runs.len() && in_run(runs[k], gpa) implies translates(
        post(gpa),
        gpa,
        gpa as int,
        attrs::<F>(runs[k].memtype),
    ) by {
        assert(run_ok(runs[k], max));
        lemma_page_in_run(runs[k], max, gpa);
        lemma_same_frame(gpa, a.page);
        assert(!in_run(runs[k], a.page));
    }
    assert forall|j: int, gpa: u64|
        #![trigger aliases[j], post(gpa)]
        0 <= j < i + 1 && page(gpa) == aliases[j].page implies post(gpa) == Some(
        Leaf { addr: aliases[j].target, level: 1, attrs: alias_attrs::<F>() },
    ) by {
        lemma_alias_fits(runs, aliases, caps, j);
        lemma_same_frame(gpa, a.page);
        if j < i {
            assert(aliases[j].page != aliases[i].page);
        }
    }
    assert forall|gpa: u64|
        #![trigger post(gpa)]
        gpa < GPA_END && (forall|k: int| 0 <= k < runs.len() ==> !in_run(#[trigger] runs[k], gpa))
            && (forall|j: int|
            0 <= j < i + 1 ==> #[trigger] aliases[j].page != page(gpa)) implies post(
        gpa,
    ) is None by {
        lemma_same_frame(gpa, a.page);
        assert(aliases[i].page != page(gpa));
    }
}

/// The root's tables are well formed as `new` makes them, from `build`'s tables for `runs`, with
/// `aliases` mapped.
pub proof fn lemma_new<F: Nested, M: TableMem>(
    ept: Root<F, M>,
    runs: Seq<Run>,
    aliases: Seq<Alias>,
    caps: Caps,
)
    requires
        valid(runs, caps),
        aliases_ok(aliases, runs, caps),
        ept.table().wf(),
        ept.table().spec_levels() == 4,
        ept.table().spec_max_leaf() == max_leaf(caps),
        ept.table().spec_max_phys() == max_phys(caps),
        aliased::<F>(ept.table()@, runs, aliases, aliases.len() as int),
        ept.types() == run_types(runs),
        ept.hidden() == Set::<u64>::empty(),
        ept.aliases() == alias_map(aliases),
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
    assert forall|p: u64| #[trigger] ept.aliases().contains_key(p) implies {
        &&& p % 0x1000 == 0
        &&& p + 0x1000 <= max
        &&& ept.aliases()[p] % 0x1000 == 0
        &&& ept.aliases()[p] + 0x1000 <= max
        &&& !types.contains_key(p)
        &&& !types.contains_key(ept.aliases()[p])
    } by {
        let j = choose|j: int| 0 <= j < aliases.len() && #[trigger] aliases[j].page == p;
        lemma_alias_index(aliases, runs, caps, j);
        assert(alias_ok(aliases[j], runs, max));
    }
    assert forall|gpa: u64| gpa < GPA_END implies reaches::<F>(
        #[trigger] ept.table()@(gpa),
        types,
        Set::<u64>::empty(),
        alias_map(aliases),
        gpa,
    ) by {
        lemma_reaches_new::<F>(ept.table()@, runs, aliases, caps, gpa);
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

/// From the start of a frame, `a`, to the start of a later one, `b`, there's a whole number of frames,
/// and at least one.
pub proof fn lemma_frames_between(a: u64, b: u64)
    requires
        a < b,
        a % 0x1000 == 0,
        b % 0x1000 == 0,
    ensures
        a + 0x1000 <= b,
        (b - a) / 0x1000 > 0,
        (b - a) / 0x1000 * 0x1000 == b - a,
{
    lemma_sub_mod_noop(b as int, a as int, 0x1000);
    lemma_fundamental_div_mod(b - a, 0x1000);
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

/// What `new` makes of `build`'s tables, with `aliases` mapped, reaches each address as the runs
/// and the aliases say.
proof fn lemma_reaches_new<F: Nested>(
    view: spec_fn(u64) -> Option<Leaf<F::Attrs>>,
    runs: Seq<Run>,
    aliases: Seq<Alias>,
    caps: Caps,
    gpa: u64,
)
    requires
        valid(runs, caps),
        aliases_ok(aliases, runs, caps),
        aliased::<F>(view, runs, aliases, aliases.len() as int),
        gpa < GPA_END,
    ensures
        reaches::<F>(view(gpa), run_types(runs), Set::<u64>::empty(), alias_map(aliases), gpa),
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
        if exists|j: int| 0 <= j < aliases.len() && #[trigger] aliases[j].page == f {
            let j = choose|j: int| 0 <= j < aliases.len() && #[trigger] aliases[j].page == f;
            lemma_alias_index(aliases, runs, caps, j);
            assert(view(gpa) == Some(
                Leaf { addr: aliases[j].target, level: 1, attrs: alias_attrs::<F>() },
            ));
        } else {
            assert forall|j: int| 0 <= j < aliases.len() implies #[trigger] aliases[j].page != page(
                gpa,
            ) by {}
            assert(!alias_map(aliases).contains_key(f));
        }
    }
}

/// Splitting the page that maps `frame`, at `level`, keeps the root's tables well formed, and the
/// page that maps `frame` is one level down.
pub proof fn lemma_split<F: Nested, M: TableMem>(
    pre: Root<F, M>,
    post: Root<F, M>,
    frame: u64,
    level: nat,
)
    requires
        pre.wf(),
        2 <= level <= 3,
        pre.types().contains_key(frame),
        !pre.hidden().contains(frame),
        pre.table()@(frame) matches Some(leaf) && leaf.level == level,
        post.types() == pre.types(),
        post.hidden() == pre.hidden(),
        post.aliases() == pre.aliases(),
        post.table().wf(),
        post.table().same_shape(&pre.table()),
        forall|v: u64| #[trigger]
            post.table()@(v) == if same_page(v, frame, level, 4) {
                Some(
                    Leaf {
                        addr: (pre.table()@(frame)->0.addr + table_index(v, (level - 1) as nat)
                            * page_size((level - 1) as nat)) as u64,
                        level: (level - 1) as u64,
                        attrs: pre.table()@(frame)->0.attrs,
                    },
                )
            } else {
                pre.table()@(v)
            },
        forall|v: u64, l: nat| #[trigger] pre.table().slot(v, l) ==> post.table().slot(v, l),
    ensures
        post.wf(),
        post.table()@(frame) matches Some(leaf) && leaf.level == level - 1,
{
    let (t, u) = (pre.table(), post.table());
    lemma_visible(pre, frame);
    assert forall|gpa: u64| gpa < GPA_END implies reaches::<F>(
        #[trigger] u@(gpa),
        post.types(),
        post.hidden(),
        post.aliases(),
        gpa,
    ) by {
        if same_page(gpa, frame, level, 4) {
            t.lemma_same_leaf(frame, gpa);
            assert(reaches::<F>(t@(gpa), pre.types(), pre.hidden(), pre.aliases(), gpa));
            assert(reaches::<F>(t@(frame), pre.types(), pre.hidden(), pre.aliases(), frame));
            lemma_split_offset(gpa, level);
            lemma_same_large_page(gpa, frame, level);
        }
    }
    assert(same_page(frame, frame, level, 4));
}

/// Unmapping the 4 KiB page of `frame` hides it.
pub proof fn lemma_hide<F: Nested, M: TableMem>(pre: Root<F, M>, post: Root<F, M>, frame: u64)
    requires
        pre.wf(),
        pre.types().contains_key(frame),
        !pre.hidden().contains(frame),
        pre.table()@(frame) matches Some(leaf) && leaf.level == 1,
        post.types() == pre.types(),
        post.hidden() == pre.hidden().insert(frame),
        post.aliases() == pre.aliases(),
        post.table().wf(),
        post.table().same_shape(&pre.table()),
        forall|v: u64| #[trigger]
            post.table()@(v) == if same_page(v, frame, 1, 4) {
                None
            } else {
                pre.table()@(v)
            },
        post.table().slot(frame, 1),
        forall|v: u64, l: nat| #[trigger] pre.table().slot(v, l) ==> post.table().slot(v, l),
    ensures
        post.wf(),
{
    lemma_visible(pre, frame);
    assert forall|gpa: u64| gpa < GPA_END implies reaches::<F>(
        #[trigger] post.table()@(gpa),
        post.types(),
        post.hidden(),
        post.aliases(),
        gpa,
    ) by {
        lemma_same_frame(gpa, frame);
        assert(reaches::<F>(pre.table()@(gpa), pre.types(), pre.hidden(), pre.aliases(), gpa));
    }
}

/// Mapping the 4 KiB page of a hidden `frame` back, with memory type `memtype`, reveals it.
pub proof fn lemma_reveal<F: Nested, M: TableMem>(
    pre: Root<F, M>,
    post: Root<F, M>,
    frame: u64,
    memtype: u8,
)
    requires
        pre.wf(),
        pre.hidden().contains(frame),
        memtype_ok(memtype),
        post.types() == pre.types().insert(frame, memtype),
        post.hidden() == pre.hidden().remove(frame),
        post.aliases() == pre.aliases(),
        post.table().wf(),
        post.table().same_shape(&pre.table()),
        forall|v: u64| #[trigger]
            post.table()@(v) == if same_page(v, frame, 1, 4) {
                Some(Leaf { addr: frame, level: 1, attrs: attrs::<F>(memtype) })
            } else {
                pre.table()@(v)
            },
        forall|v: u64, l: nat| #[trigger]
            pre.table().slot(v, l) && !(l == 1 && same_page(v, frame, l, 4)) ==> post.table().slot(
                v,
                l,
            ),
    ensures
        post.wf(),
{
    lemma_hidden(pre, frame);
    assert forall|gpa: u64| gpa < GPA_END implies reaches::<F>(
        #[trigger] post.table()@(gpa),
        post.types(),
        post.hidden(),
        post.aliases(),
        gpa,
    ) by {
        lemma_same_frame(gpa, frame);
        assert(reaches::<F>(pre.table()@(gpa), pre.types(), pre.hidden(), pre.aliases(), gpa));
    }
    assert forall|f: u64| #[trigger] post.hidden().contains(f) implies post.table().slot(f, 1) by {
        assert(pre.types().contains_key(f));
        lemma_same_frame(f, frame);
        assert(pre.table().slot(f, 1));
    }
}

/// Below `GPA_END`, two addresses select the same entries from `level` up exactly when they lie
/// in the same aligned block of the size that entries at `level` map.
pub proof fn lemma_page_of(x: u64, v: u64, level: nat)
    requires
        1 <= level <= 3,
        x < GPA_END,
        v < GPA_END,
    ensures
        same_page(x, v, level, 4) <==> x as nat / page_size(level) == v as nat / page_size(level),
{
    let (i1, i2, i3, i4) = (
        table_index(x, 1) == table_index(v, 1),
        table_index(x, 2) == table_index(v, 2),
        table_index(x, 3) == table_index(v, 3),
        table_index(x, 4) == table_index(v, 4),
    );
    assert((i1 && i2 && i3 && i4) == (x / 0x1000 == v / 0x1000) && (i2 && i3 && i4) == (x
        / 0x20_0000 == v / 0x20_0000) && (i3 && i4) == (x / 0x4000_0000 == v / 0x4000_0000))
        by (bit_vector)
        requires
            i1 == ((x >> 12u64) & 0x1ff == (v >> 12u64) & 0x1ff),
            i2 == ((x >> 21u64) & 0x1ff == (v >> 21u64) & 0x1ff),
            i3 == ((x >> 30u64) & 0x1ff == (v >> 30u64) & 0x1ff),
            i4 == ((x >> 39u64) & 0x1ff == (v >> 39u64) & 0x1ff),
            x < 0x1_0000_0000_0000,
            v < 0x1_0000_0000_0000,
    ;
    if x as nat / page_size(level) == v as nat / page_size(level) {
        assert forall|l: nat| level <= l <= 4 implies #[trigger] table_index(x, l) == table_index(
            v,
            l,
        ) by {
            assert(l == 1 || l == 2 || l == 3 || l == 4);
        }
    }
    if same_page(x, v, level, 4) {
        assert(table_index(x, 3) == table_index(v, 3));
        assert(table_index(x, 4) == table_index(v, 4));
        if level <= 2 {
            assert(table_index(x, 2) == table_index(v, 2));
        }
        if level == 1 {
            assert(table_index(x, 1) == table_index(v, 1));
        }
    }
}

/// The addresses in the page that maps `v`, which isn't an alias's, map to that page.
pub proof fn lemma_in_page<F: Nested, M: TableMem>(ept: Root<F, M>, v: u64, x: u64)
    requires
        ept.wf(),
        v < GPA_END,
        !ept.aliases().contains_key(page(v)),
        ept.table()@(v) matches Some(leaf) && leaf.addr <= x < leaf.addr + page_size(
            leaf.level as nat,
        ),
    ensures
        x < GPA_END,
        ept.table()@(x) == ept.table()@(v),
{
    let t = ept.table();
    let leaf = t@(v)->0;
    let size = page_size(leaf.level as nat);
    t.lemma_leaf(v);
    assert(reaches::<F>(t@(v), ept.types(), ept.hidden(), ept.aliases(), v));
    assert(x as nat / size == v as nat / size);
    lemma_page_of(x, v, leaf.level as nat);
    t.lemma_same_leaf(v, x);
}

/// A page that crosses `b`, a frame's address, is a large one, so not an alias's: a 4 KiB page at a
/// frame's address crosses no frame's address.
pub proof fn lemma_crosses_no_alias<F: Nested, M: TableMem>(ept: Root<F, M>, v: u64, b: u64)
    requires
        ept.wf(),
        v < GPA_END,
        b % 0x1000 == 0,
        ept.table()@(v) matches Some(leaf) && leaf.addr < b < leaf.addr + page_size(
            leaf.level as nat,
        ),
    ensures
        ept.table()@(v)->0.level >= 2,
        !ept.aliases().contains_key(page(v)),
{
    let t = ept.table();
    t.lemma_leaf(v);
    let a = t@(v)->0.addr;
    if t@(v)->0.level == 1 {
        assert(a % 0x1000 == 0);
        lemma_aligned(a);
        lemma_aligned(b);
        assert(a < b ==> a + 0x1000 <= b) by (bit_vector)
            requires
                a & 0xfff == 0,
                b & 0xfff == 0,
                a < 0x1_0000_0000_0000,
        ;
    }
    assert(reaches::<F>(t@(v), ept.types(), ept.hidden(), ept.aliases(), v));
}

/// No page crosses `b`, a frame's address, if no page maps it or the one that does starts there.
pub proof fn lemma_clean<F: Nested, M: TableMem>(ept: Root<F, M>, b: u64)
    requires
        ept.wf(),
        b < GPA_END,
        b % 0x1000 == 0,
        ept.table()@(b) is Some ==> ept.table()@(b)->0.addr == b || ept.table()@(b)->0.level == 1,
    ensures
        clean(ept.table()@, b),
{
    let t = ept.table();
    assert forall|v: u64| v < GPA_END && #[trigger] t@(v) is Some implies !(t@(v)->0.addr < b < t@(
        v,
    )->0.addr + page_size(t@(v)->0.level as nat)) by {
        if t@(v)->0.addr < b < t@(v)->0.addr + page_size(t@(v)->0.level as nat) {
            lemma_crosses_no_alias(ept, v, b);
            lemma_in_page(ept, v, b);
        }
    }
}

/// No page crosses `GPA_END`, where the root's tables end.
pub proof fn lemma_clean_end<F: Nested, M: TableMem>(ept: Root<F, M>)
    requires
        ept.wf(),
    ensures
        clean(ept.table()@, GPA_END),
{
    let t = ept.table();
    assert forall|v: u64| v < GPA_END && #[trigger] t@(v) is Some implies !(t@(v)->0.addr < GPA_END
        < t@(v)->0.addr + page_size(t@(v)->0.level as nat)) by {
        t.lemma_leaf(v);
    }
}

/// Splitting a page keeps every boundary that no page crossed.
pub proof fn lemma_split_clean<F: Nested, M: TableMem>(
    pre: Root<F, M>,
    post: Root<F, M>,
    frame: u64,
    level: nat,
    b: u64,
)
    requires
        pre.wf(),
        2 <= level <= 3,
        frame < GPA_END,
        pre.table()@(frame) matches Some(leaf) && leaf.level == level,
        forall|v: u64| #[trigger]
            post.table()@(v) == if same_page(v, frame, level, 4) {
                Some(
                    Leaf {
                        addr: (pre.table()@(frame)->0.addr + table_index(v, (level - 1) as nat)
                            * page_size((level - 1) as nat)) as u64,
                        level: (level - 1) as u64,
                        attrs: pre.table()@(frame)->0.attrs,
                    },
                )
            } else {
                pre.table()@(v)
            },
        clean(pre.table()@, b),
    ensures
        clean(post.table()@, b),
{
    let (t, u) = (pre.table(), post.table());
    assert(page_size(level) == 512 * page_size((level - 1) as nat));
    assert forall|v: u64| v < GPA_END && #[trigger] u@(v) is Some implies !(u@(v)->0.addr < b < u@(
        v,
    )->0.addr + page_size(u@(v)->0.level as nat)) by {
        if same_page(v, frame, level, 4) {
            let j = table_index(v, (level - 1) as nat);
            hv_paging::table::proofs::lemma_index(v, (level - 1) as nat);
            t.lemma_same_leaf(frame, v);
            t.lemma_leaf(frame);
            assert(t@(v) is Some);
            assert(j * page_size((level - 1) as nat) + page_size((level - 1) as nat) <= page_size(
                level,
            )) by (nonlinear_arith)
                requires
                    j < 512,
                    page_size(level) == 512 * page_size((level - 1) as nat),
            ;
        } else {
            assert(t@(v) is Some);
        }
    }
}

/// After the page at `gpa`, one of the root's frames, which starts there, no page crosses the
/// page's end.
pub proof fn lemma_page_end<F: Nested, M: TableMem>(ept: Root<F, M>, gpa: u64)
    requires
        ept.wf(),
        gpa < GPA_END,
        ept.types().contains_key(gpa),
        ept.table()@(gpa) matches Some(leaf) && leaf.addr == gpa,
    ensures
        clean(ept.table()@, (gpa + page_size(ept.table()@(gpa)->0.level as nat)) as u64),
        (gpa + page_size(ept.table()@(gpa)->0.level as nat)) % 0x1000 == 0,
{
    let t = ept.table();
    let s = page_size(t@(gpa)->0.level as nat);
    let e = (gpa + s) as u64;
    t.lemma_leaf(gpa);
    assert(gpa % 0x1000 == 0 && s % 0x1000 == 0 && e == gpa + s);
    assert(e % 0x1000 == 0);
    assert(page(gpa) == gpa);
    assert forall|v: u64| v < GPA_END && #[trigger] t@(v) is Some implies !(t@(v)->0.addr < e < t@(
        v,
    )->0.addr + page_size(t@(v)->0.level as nat)) by {
        if t@(v)->0.addr < e < t@(v)->0.addr + page_size(t@(v)->0.level as nat) {
            lemma_crosses_no_alias(ept, v, e);
            lemma_in_page(ept, v, (e - 1) as u64);
            lemma_in_page(ept, gpa, (e - 1) as u64);
        }
    }
}

/// A page at `level` that starts before the end of the frame at `gpa` starts at or below `gpa`:
/// its start is aligned to its size, and so to 4 KiB.
proof fn lemma_below_frame(addr: u64, level: nat, gpa: u64)
    requires
        1 <= level <= 3,
        addr as nat % page_size(level) == 0,
        gpa % 0x1000 == 0,
        gpa < GPA_END,
        addr < gpa + 0x1000,
    ensures
        addr <= gpa,
{
    if level == 2 {
        assert(addr % 0x20_0000 == 0 ==> addr % 0x1000 == 0) by (bit_vector);
    } else if level == 3 {
        assert(addr % 0x4000_0000 == 0 ==> addr % 0x1000 == 0) by (bit_vector);
    }
    assert(addr <= gpa) by (bit_vector)
        requires
            addr % 0x1000 == 0,
            gpa % 0x1000 == 0,
            gpa < 0x1_0000_0000_0000,
            addr < gpa + 0x1000,
    ;
}

/// After the hidden frame at `gpa`, no page crosses the frame's end.
pub proof fn lemma_hidden_end<F: Nested, M: TableMem>(ept: Root<F, M>, gpa: u64)
    requires
        ept.wf(),
        gpa < GPA_END,
        gpa % 0x1000 == 0,
        ept.table()@(gpa) is None,
    ensures
        clean(ept.table()@, (gpa + 0x1000) as u64),
        (gpa + 0x1000) % 0x1000 == 0,
{
    let t = ept.table();
    let e = (gpa + 0x1000) as u64;
    assert(e % 0x1000 == 0) by (bit_vector)
        requires
            gpa % 0x1000 == 0,
            gpa < 0x1_0000_0000_0000,
            e == gpa + 0x1000,
    ;
    assert forall|v: u64| v < GPA_END && #[trigger] t@(v) is Some implies !(t@(v)->0.addr < e < t@(
        v,
    )->0.addr + page_size(t@(v)->0.level as nat)) by {
        if t@(v)->0.addr < e < t@(v)->0.addr + page_size(t@(v)->0.level as nat) {
            t.lemma_leaf(v);
            lemma_below_frame(t@(v)->0.addr, t@(v)->0.level as nat, gpa);
            lemma_crosses_no_alias(ept, v, e);
            lemma_in_page(ept, v, gpa);
        }
    }
}

/// Changing the attributes of the page at `gpa` moves no page, so every boundary that no page
/// crossed stays one.
pub proof fn lemma_protect_clean<F: Nested, M: TableMem>(
    pre: Root<F, M>,
    post: Root<F, M>,
    gpa: u64,
    attrs: F::Attrs,
    b: u64,
)
    requires
        pre.wf(),
        gpa < GPA_END,
        pre.table()@(gpa) is Some,
        forall|v: u64| #[trigger]
            post.table()@(v) == if same_page(v, gpa, pre.table()@(gpa)->0.level as nat, 4) {
                Some(
                    Leaf {
                        addr: pre.table()@(gpa)->0.addr,
                        level: pre.table()@(gpa)->0.level,
                        attrs,
                    },
                )
            } else {
                pre.table()@(v)
            },
        clean(pre.table()@, b),
    ensures
        clean(post.table()@, b),
{
    let (t, u) = (pre.table(), post.table());
    assert forall|v: u64| v < GPA_END && #[trigger] u@(v) is Some implies !(u@(v)->0.addr < b < u@(
        v,
    )->0.addr + page_size(u@(v)->0.level as nat)) by {
        if same_page(v, gpa, t@(gpa)->0.level as nat, 4) {
            t.lemma_same_leaf(gpa, v);
        }
        assert(t@(v) is Some);
    }
}

/// The frames of the page at `gpa`, which starts there and lies in `run` from `gpa` on, take the
/// run's memory type when the page does.
pub proof fn lemma_retype_page<F: Nested, M: TableMem>(
    pre: Root<F, M>,
    post: Root<F, M>,
    gpa: u64,
    run: Run,
    types: IMap<u64, u8>,
)
    requires
        pre.wf(),
        memtype_ok(run.memtype),
        run.start <= gpa < GPA_END,
        pre.types() == retyped(types, run, gpa),
        pre.types().contains_key(gpa),
        pre.table()@(gpa) matches Some(leaf) && leaf.addr == gpa,
        post.types() == retyped(
            types,
            run,
            (gpa + page_size(pre.table()@(gpa)->0.level as nat)) as u64,
        ),
        post.hidden() == pre.hidden(),
        post.aliases() == pre.aliases(),
        post.table().wf(),
        post.table().same_shape(&pre.table()),
        forall|v: u64| #[trigger]
            post.table()@(v) == if same_page(v, gpa, pre.table()@(gpa)->0.level as nat, 4) {
                Some(
                    Leaf {
                        addr: gpa,
                        level: pre.table()@(gpa)->0.level,
                        attrs: attrs::<F>(run.memtype),
                    },
                )
            } else {
                pre.table()@(v)
            },
        forall|v: u64, l: nat| #[trigger] pre.table().slot(v, l) ==> post.table().slot(v, l),
    ensures
        post.wf(),
{
    let u = post.table();
    assert forall|x: u64| x < GPA_END implies reaches::<F>(
        #[trigger] u@(x),
        post.types(),
        post.hidden(),
        post.aliases(),
        x,
    ) by {
        lemma_retype_page_at(pre, post, gpa, run, types, x);
    }
    assert forall|f: u64| #[trigger] post.types().contains_key(f) implies memtype_ok(
        post.types()[f],
    ) by {
        assert(pre.types().contains_key(f));
    }
}

/// The page at `gpa` that an entry at `level` maps, which starts at a multiple of its size, holds
/// `x` exactly when it holds `x`'s frame.
proof fn lemma_page_holds(x: u64, gpa: u64, level: nat)
    requires
        1 <= level <= 3,
        x < GPA_END,
        gpa < GPA_END,
        gpa as nat % page_size(level) == 0,
    ensures
        same_page(x, gpa, level, 4) <==> gpa <= page(x) < gpa + page_size(level),
{
    let f = page(x);
    lemma_page_of(x, gpa, level);
    if level == 1 {
        assert((x / 0x1000 == gpa / 0x1000) == (gpa <= f < gpa + 0x1000)) by (bit_vector)
            requires
                gpa % 0x1000 == 0,
                f == x - x % 0x1000,
                x < 0x1_0000_0000_0000,
                gpa < 0x1_0000_0000_0000,
        ;
    } else if level == 2 {
        assert((x / 0x20_0000 == gpa / 0x20_0000) == (gpa <= f < gpa + 0x20_0000)) by (bit_vector)
            requires
                gpa % 0x20_0000 == 0,
                f == x - x % 0x1000,
                x < 0x1_0000_0000_0000,
                gpa < 0x1_0000_0000_0000,
        ;
    } else {
        assert((x / 0x4000_0000 == gpa / 0x4000_0000) == (gpa <= f < gpa + 0x4000_0000))
            by (bit_vector)
            requires
                gpa % 0x4000_0000 == 0,
                f == x - x % 0x1000,
                x < 0x1_0000_0000_0000,
                gpa < 0x1_0000_0000_0000,
        ;
    }
}

/// `lemma_retype_page` at address `x`: its page, whether the protect changed it or not, is what
/// the frames say after the retype.
proof fn lemma_retype_page_at<F: Nested, M: TableMem>(
    pre: Root<F, M>,
    post: Root<F, M>,
    gpa: u64,
    run: Run,
    types: IMap<u64, u8>,
    x: u64,
)
    requires
        pre.wf(),
        memtype_ok(run.memtype),
        run.start <= gpa < GPA_END,
        x < GPA_END,
        pre.types() == retyped(types, run, gpa),
        pre.types().contains_key(gpa),
        pre.table()@(gpa) matches Some(leaf) && leaf.addr == gpa,
        post.types() == retyped(
            types,
            run,
            (gpa + page_size(pre.table()@(gpa)->0.level as nat)) as u64,
        ),
        post.hidden() == pre.hidden(),
        post.aliases() == pre.aliases(),
        post.table()@(x) == if same_page(x, gpa, pre.table()@(gpa)->0.level as nat, 4) {
            Some(
                Leaf {
                    addr: gpa,
                    level: pre.table()@(gpa)->0.level,
                    attrs: attrs::<F>(run.memtype),
                },
            )
        } else {
            pre.table()@(x)
        },
    ensures
        reaches::<F>(post.table()@(x), post.types(), post.hidden(), post.aliases(), x),
{
    let t = pre.table();
    let level = t@(gpa)->0.level as nat;
    t.lemma_leaf(gpa);
    assert(gpa as nat % page_size(level) == 0);
    assert(page(gpa) == gpa);
    assert(!pre.aliases().contains_key(gpa));
    assert(reaches::<F>(t@(x), pre.types(), pre.hidden(), pre.aliases(), x));
    lemma_page_holds(x, gpa, level);
    if same_page(x, gpa, level, 4) {
        t.lemma_same_leaf(gpa, x);
    }
}

/// Retyping reaches `gpa`, a frame of the root's that no page crosses: the tables map it by its
/// own page from `gpa`, or by none if it's hidden.
pub proof fn lemma_retype_at<F: Nested, M: TableMem>(
    ept: Root<F, M>,
    gpa: u64,
    run: Run,
    types: IMap<u64, u8>,
)
    requires
        ept.wf(),
        gpa < GPA_END,
        types.contains_key(gpa),
        ept.types() == retyped(types, run, gpa),
        clean(ept.table()@, gpa),
    ensures
        ept.types().contains_key(gpa),
        ept.table()@(gpa) is Some ==> ept.table()@(gpa)->0.addr == gpa,
        ept.table()@(gpa) is None ==> ept.hidden().contains(gpa),
{
    let t = ept.table();
    assert(ept.types().contains_key(gpa));
    assert(gpa % 0x1000 == 0 && page(gpa) == gpa);
    assert(!ept.aliases().contains_key(gpa));
    assert(reaches::<F>(t@(gpa), ept.types(), ept.hidden(), ept.aliases(), gpa));
    if t@(gpa) is Some {
        t.lemma_leaf(gpa);
        assert(!(t@(gpa)->0.addr < gpa < t@(gpa)->0.addr + page_size(t@(gpa)->0.level as nat)));
    }
}

/// A hidden frame of `run`, at `gpa`, takes the run's memory type with no change to the tables.
pub proof fn lemma_retype_hidden<F: Nested, M: TableMem>(
    pre: Root<F, M>,
    post: Root<F, M>,
    gpa: u64,
    run: Run,
    types: IMap<u64, u8>,
)
    requires
        pre.wf(),
        memtype_ok(run.memtype),
        run.start <= gpa < GPA_END,
        gpa % 0x1000 == 0,
        pre.types() == retyped(types, run, gpa),
        pre.types().contains_key(gpa),
        pre.table()@(gpa) is None,
        post.table() == pre.table(),
        post.hidden() == pre.hidden(),
        post.aliases() == pre.aliases(),
        post.types() == retyped(types, run, (gpa + 0x1000) as u64),
    ensures
        post.wf(),
{
    let t = pre.table();
    assert(reaches::<F>(t@(gpa), pre.types(), pre.hidden(), pre.aliases(), gpa));
    assert forall|x: u64| x < GPA_END implies reaches::<F>(
        #[trigger] t@(x),
        post.types(),
        post.hidden(),
        post.aliases(),
        x,
    ) by {
        assert(reaches::<F>(t@(x), pre.types(), pre.hidden(), pre.aliases(), x));
        if pre.types().contains_key(page(x)) && gpa < page(x) {
            lemma_frames_between(gpa, page(x));
        }
    }
    assert forall|f: u64| #[trigger] post.types().contains_key(f) implies memtype_ok(
        post.types()[f],
    ) by {
        assert(pre.types().contains_key(f));
    }
}

/// In a leaf that maps guest frame `g`'s address onto itself, the frame of `g` is `g`.
proof fn lemma_identity_frame<F: Nested>(g: nat, leaf: Leaf<F::Attrs>)
    requires
        g < MAX_GFN,
        1 <= leaf.level <= 3,
        leaf.addr + (g * 0x1000) % page_size(leaf.level as nat) == g * 0x1000,
    ensures
        page_of::<F>(leaf, g).frame == g,
{
    // Each step in its own context, which keeps this arithmetic clear of the module's.
    let x = g * 0x1000;
    let a = leaf.addr as int;
    if leaf.level == 1 {
        assert(a / 0x1000 == g) by (nonlinear_arith)
            requires
                a + x % 0x1000 == x,
                x == g * 0x1000,
        ;
    } else if leaf.level == 2 {
        let (q, r) = (g / 512, g % 512);
        assert(a / 0x1000 + r == g) by (nonlinear_arith)
            requires
                a + x % 0x20_0000 == x,
                x == g * 0x1000,
                q == g / 512,
                r == g % 512,
        ;
    } else {
        let (q, r) = (g / 0x4_0000, g % 0x4_0000);
        assert(a / 0x1000 + r == g) by (nonlinear_arith)
            requires
                a + x % 0x4000_0000 == x,
                x == g * 0x1000,
                q == g / 0x4_0000,
                r == g % 0x4_0000,
        ;
    }
}

/// The attributes of the root's pages are valid, and grant every right.
proof fn lemma_attrs<F: Nested>(memtype: u8)
    ensures
        F::attrs_wf(attrs::<F>(memtype)),
        F::rights(attrs::<F>(memtype)) == (Rights { read: true, write: true, execute: true }),
{
    let rights = Rights { read: true, write: true, execute: true };
    F::lemma_page(rights, memtype_of(memtype), true, false);
}

/// The attributes of the root's aliases are valid, and grant reads alone.
proof fn lemma_alias_attrs<F: Nested>()
    ensures
        F::attrs_wf(alias_attrs::<F>()),
        F::rights(alias_attrs::<F>()) == (Rights { read: true, write: false, execute: false }),
{
    F::lemma_page(
        Rights { read: true, write: false, execute: false },
        MemType::Uncacheable,
        true,
        false,
    );
}

/// A memory that holds the tables of a well-formed root's tables, whatever other frames it holds,
/// translates each guest frame as the root's pages say.
pub proof fn lemma_translations<F: Nested, M: TableMem>(ept: Root<F, M>, m: Map<u64, Seq<u64>>)
    requires
        ept.wf(),
        ept.table().contents().submap_of(m),
    ensures
        translations::<F>(m, ept.table().spec_root()) == ept.pages(),
{
    broadcast use vstd::set_lib::range_set_properties;

    let t = ept.table();
    let root = t.spec_root();
    t.lemma_walk_supermap(m);
    let tr = translations::<F>(m, root);
    assert forall|g: nat| #[trigger] tr.contains_key(g) == ept.pages().contains_key(g) by {
        if g < MAX_GFN {
            lemma_gpa(g as u64);
            let x = (g * 0x1000) as u64;
            assert(walk::<F>(m, root, 4, x) == t@(x));
            assert(reaches::<F>(t@(x), ept.types(), ept.hidden(), ept.aliases(), x));
        }
    }
    assert forall|g: nat| #[trigger] tr.contains_key(g) implies tr[g] == ept.pages()[g] by {
        lemma_gpa(g as u64);
        let x = (g * 0x1000) as u64;
        assert(walk::<F>(m, root, 4, x) == t@(x));
        assert(reaches::<F>(t@(x), ept.types(), ept.hidden(), ept.aliases(), x));
        t.lemma_leaf(x);
        if ept.aliases().contains_key(x) {
            lemma_alias_attrs::<F>();
        } else {
            lemma_identity_frame::<F>(g, t@(x)->0);
            lemma_attrs::<F>(ept.types()[x]);
        }
    }
    assert(tr =~= ept.pages());
}

/// A root's tables whose history went through memories that each translate as its pages did
/// before or do after go from old to new, guest frame by guest frame.
pub proof fn lemma_old_or_new_pages<F: Nested, M: TableMem>(old: Root<F, M>, new: Root<F, M>)
    requires
        new.table().spec_root() == old.table().spec_root(),
        old.history().len() <= new.history().len(),
        forall|k: int|
            0 <= k < old.history().len() ==> #[trigger] new.history()[k] == old.history()[k],
        forall|k: int|
            old.history().len() <= k < new.history().len() ==> translations::<F>(
                #[trigger] new.history()[k],
                old.table().spec_root(),
            ) == old.pages() || translations::<F>(new.history()[k], old.table().spec_root())
                == new.pages(),
    ensures
        old_or_new_pages(old.memories(), new.memories(), old.pages(), new.pages()),
{
    assert forall|k: int| 0 <= k < old.memories().len() implies #[trigger] new.memories()[k]
        == old.memories()[k] by {
        assert(new.history()[k] == old.history()[k]);
    }
    assert forall|k: int, g: nat|
        old.memories().len() <= k < new.memories().len()
            && #[trigger] new.memories()[k].contains_key(g) implies (old.pages().contains_key(g)
        && new.memories()[k][g] == old.pages()[g]) || (new.pages().contains_key(g)
        && new.memories()[k][g] == new.pages()[g]) by {
        assert(new.memories()[k] == translations::<F>(new.history()[k], new.table().spec_root()));
    }
}

/// The history's last memory is the current one, which translates each guest frame as the root's
/// pages say.
pub proof fn lemma_memories_current<F: Nested, M: TableMem>(ept: Root<F, M>)
    requires
        ept.wf(),
        ept.table().synced(),
    ensures
        0 < ept.memories().len(),
        ept.memories().last() == ept.pages(),
{
    lemma_translations(ept, ept.table().contents());
    assert(ept.memories().last() == translations::<F>(
        ept.history().last(),
        ept.table().spec_root(),
    ));
}

/// Each memory of the history has its translations in `memories()`, and the walks of the current
/// memory read only well-formed entries: where the discipline that each call keeps (`steps_from`)
/// starts, for the root's tables as they were built. Their pages are at most 1 GiB.
pub proof fn lemma_history<F: Nested, M: TableMem>(ept: Root<F, M>)
    requires
        ept.wf(),
        ept.table().synced(),
    ensures
        ept.memories().len() == ept.history().len(),
        disciplined::<F>(
            ept.history(),
            ept.history().len() - 1,
            ept.table().spec_root(),
            4,
            ept.table().spec_max_leaf() as nat,
            ept.table().spec_max_phys(),
        ),
        ept.table().spec_max_leaf() <= 3,
{
    ept.table().lemma_disciplined_start();
}

/// The current memory of the history holds exactly the tables, at aligned addresses below 2^52:
/// what the root's port says of them, for T4's O1.
pub proof fn lemma_tables<F: Nested, M: TableMem>(ept: Root<F, M>)
    requires
        ept.wf(),
        ept.table().synced(),
    ensures
        0 < ept.history().len(),
        ept.history().last().dom() == ept.frames(),
        forall|t: u64| #[trigger] ept.frames().contains(t) ==> t % 0x1000 == 0 && t < MAX_PHYS,
{
    ept.table().lemma_frames();
    ept.table().lemma_frames_ok();
}

/// Retyping frames keeps the root's pages: only memory types change.
pub proof fn lemma_retyped_pages<F: Nested, M: TableMem>(pre: Root<F, M>, post: Root<F, M>)
    requires
        post.hidden() == pre.hidden(),
        post.aliases() == pre.aliases(),
        forall|f: u64| #[trigger] post.types().contains_key(f) == pre.types().contains_key(f),
    ensures
        post.pages() == pre.pages(),
{
    assert(post.pages() =~= pre.pages());
}

/// A split of the root's tables adds memories that each hold its tables before, but for the last,
/// which holds them after: all translate as the root's pages, which the split keeps. So a run of
/// changes from `orig` whose memories all translate as `orig`'s pages keeps doing so.
pub proof fn lemma_split_history<F: Nested, M: TableMem>(
    pre: Root<F, M>,
    post: Root<F, M>,
    orig: Root<F, M>,
)
    requires
        pre.wf(),
        post.wf(),
        pre.pages() == orig.pages(),
        post.pages() == orig.pages(),
        pre.table().spec_root() == orig.table().spec_root(),
        post.table().spec_root() == orig.table().spec_root(),
        orig.history().len() <= pre.history().len(),
        forall|k: int|
            0 <= k < orig.history().len() ==> #[trigger] pre.history()[k] == orig.history()[k],
        forall|k: int|
            orig.history().len() <= k < pre.history().len() ==> translations::<F>(
                #[trigger] pre.history()[k],
                orig.table().spec_root(),
            ) == orig.pages(),
        steps(pre.history(), post.history(), pre.table().contents(), post.table().contents()),
    ensures
        orig.history().len() <= post.history().len(),
        forall|k: int|
            0 <= k < orig.history().len() ==> #[trigger] post.history()[k] == orig.history()[k],
        forall|k: int|
            orig.history().len() <= k < post.history().len() ==> translations::<F>(
                #[trigger] post.history()[k],
                orig.table().spec_root(),
            ) == orig.pages(),
{
    let n = pre.history().len();
    assert forall|k: int| 0 <= k < n implies #[trigger] post.history()[k] == pre.history()[k] by {
        assert(post.history().subrange(0, n as int)[k] == post.history()[k]);
    }
    assert forall|k: int| orig.history().len() <= k < post.history().len() implies translations::<
        F,
    >(#[trigger] post.history()[k], orig.table().spec_root()) == orig.pages() by {
        if k < n {
            assert(post.history()[k] == pre.history()[k]);
        } else if k < post.history().len() - 1 {
            lemma_translations(pre, post.history()[k]);
        } else {
            lemma_translations(post, post.history()[k]);
        }
    }
}

/// A change that writes the root's tables once adds one memory, which holds the tables after it, so
/// it translates as the root's pages after the change.
pub proof fn lemma_write_history<F: Nested, M: TableMem>(
    pre: Root<F, M>,
    post: Root<F, M>,
    orig: Root<F, M>,
)
    requires
        post.wf(),
        post.table().spec_root() == orig.table().spec_root(),
        orig.history().len() <= pre.history().len(),
        forall|k: int|
            0 <= k < orig.history().len() ==> #[trigger] pre.history()[k] == orig.history()[k],
        forall|k: int|
            orig.history().len() <= k < pre.history().len() ==> translations::<F>(
                #[trigger] pre.history()[k],
                orig.table().spec_root(),
            ) == orig.pages(),
        post.history() == pre.history().push(post.table().contents()),
    ensures
        orig.history().len() <= post.history().len(),
        forall|k: int|
            0 <= k < orig.history().len() ==> #[trigger] post.history()[k] == orig.history()[k],
        forall|k: int|
            orig.history().len() <= k < post.history().len() ==> translations::<F>(
                #[trigger] post.history()[k],
                orig.table().spec_root(),
            ) == orig.pages() || translations::<F>(post.history()[k], orig.table().spec_root())
                == post.pages(),
{
    lemma_translations(post, post.table().contents());
    assert forall|k: int| orig.history().len() <= k < post.history().len() implies translations::<
        F,
    >(#[trigger] post.history()[k], orig.table().spec_root()) == orig.pages() || translations::<F>(
        post.history()[k],
        orig.table().spec_root(),
    ) == post.pages() by {
        if k < pre.history().len() {
            assert(post.history()[k] == pre.history()[k]);
        }
    }
}

/// A change of the root's tables whose memories, from `pre`'s current one on, follow one another
/// as hardware that walks the tables needs, after changes from `orig` that did too, leaves the
/// history so from `orig`'s current memory on.
pub proof fn lemma_steps_from<F: Nested, M: TableMem>(
    orig: Root<F, M>,
    pre: Root<F, M>,
    post: Root<F, M>,
)
    requires
        pre.steps_from(&orig),
        pre.history().len() <= post.history().len(),
        forall|k: int|
            0 <= k < pre.history().len() ==> #[trigger] post.history()[k] == pre.history()[k],
        disciplined::<F>(
            post.history(),
            pre.history().len() - 1,
            orig.table().spec_root(),
            4,
            orig.table().spec_max_leaf() as nat,
            orig.table().spec_max_phys(),
        ),
        growing(post.history(), pre.history().len() - 1),
        pre.table().same_shape(&orig.table()),
        post.table().same_shape(&orig.table()),
    ensures
        post.steps_from(&orig),
{
    hv_paging::table::proofs::lemma_disciplined_concat::<F>(
        pre.history(),
        orig.history().len() - 1,
        post.history(),
        orig.table().spec_root(),
        4,
        orig.table().spec_max_leaf() as nat,
        orig.table().spec_max_phys(),
    );
    hv_paging::table::proofs::lemma_growing_concat(
        pre.history(),
        orig.history().len() - 1,
        post.history(),
    );
}

/// Retyping keeps all of `ept` before it changes anything.
pub proof fn lemma_retype_kept_start<F: Nested, M: TableMem>(ept: Root<F, M>)
    requires
        ept.wf(),
        ept.table().synced(),
    ensures
        ept.retype_kept(&ept),
{
    reveal(Root::retype_kept);
    ept.table().lemma_disciplined_start();
}

/// A protect of the page at `gpa` with attributes `attrs`, which retypes it, keeps what retyping
/// kept of `old`: it moves no page and keeps the pages, and its memory translates as they do.
pub proof fn lemma_retype_kept_page<F: Nested, M: TableMem>(
    old: Root<F, M>,
    pre: Root<F, M>,
    post: Root<F, M>,
    gpa: u64,
    attrs: F::Attrs,
)
    requires
        pre.retype_kept(&old),
        pre.wf(),
        post.wf(),
        gpa < GPA_END,
        pre.table()@(gpa) is Some,
        forall|v: u64| #[trigger]
            post.table()@(v) == if same_page(v, gpa, pre.table()@(gpa)->0.level as nat, 4) {
                Some(
                    Leaf {
                        addr: pre.table()@(gpa)->0.addr,
                        level: pre.table()@(gpa)->0.level,
                        attrs,
                    },
                )
            } else {
                pre.table()@(v)
            },
        post.hidden() == pre.hidden(),
        post.aliases() == pre.aliases(),
        forall|f: u64| #[trigger] post.types().contains_key(f) == pre.types().contains_key(f),
        post.table().same_shape(&pre.table()),
        post.frames() == pre.frames(),
        post.history() == pre.history().push(post.table().contents()),
        disciplined::<F>(
            post.history(),
            pre.history().len() - 1,
            pre.table().spec_root(),
            4,
            pre.table().spec_max_leaf() as nat,
            pre.table().spec_max_phys(),
        ),
        growing(post.history(), pre.history().len() - 1),
    ensures
        post.retype_kept(&old),
{
    reveal(Root::retype_kept);
    lemma_retyped_pages(pre, post);
    lemma_write_history(pre, post, old);
    assert forall|c: u64| clean(old.table()@, c) implies #[trigger] clean(post.table()@, c) by {
        lemma_protect_clean(pre, post, gpa, attrs, c);
    }
    lemma_steps_from(old, pre, post);
}

/// Retyping a hidden frame changes no table, so it keeps what retyping kept of `old`.
pub proof fn lemma_retype_kept_hidden<F: Nested, M: TableMem>(
    old: Root<F, M>,
    pre: Root<F, M>,
    post: Root<F, M>,
)
    requires
        pre.retype_kept(&old),
        post.table() == pre.table(),
        post.hidden() == pre.hidden(),
        post.aliases() == pre.aliases(),
        forall|f: u64| #[trigger] post.types().contains_key(f) == pre.types().contains_key(f),
    ensures
        post.retype_kept(&old),
{
    reveal(Root::retype_kept);
    lemma_retyped_pages(pre, post);
}

/// What retyping kept of `old` is what `Root::retype_within` promises of the tables and their
/// history.
pub proof fn lemma_retype_kept_end<F: Nested, M: TableMem>(old: Root<F, M>, new: Root<F, M>)
    requires
        new.retype_kept(&old),
    ensures
        new.hidden() == old.hidden(),
        new.aliases() == old.aliases(),
        new.table().spec_root() == old.table().spec_root(),
        new.table().same_shape(&old.table()),
        new.frames() == old.frames(),
        forall|c: u64| clean(old.table()@, c) ==> #[trigger] clean(new.table()@, c),
        old_or_new_pages(old.memories(), new.memories(), old.pages(), new.pages()),
        new.steps_from(&old),
{
    reveal(Root::retype_kept);
    lemma_old_or_new_pages(old, new);
}

} // verus!
