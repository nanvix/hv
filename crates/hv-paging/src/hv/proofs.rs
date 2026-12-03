// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about hv's address space: where the walked bits of its addresses lie, how mapping its
//! segments and the direct map's ranges one after the other comes to `maps`, and what hardware's
//! walk of the tables then finds.

use vstd::prelude::*;

use hv_hwspec::addr::PhysMem;
use hv_hwspec::paging::{PagingMode, WalkResult, is_canonical, walk};

use super::spec::*;
use super::{Caps, DIRECT_BASE, Range, Segment};
use crate::format::MAX_PHYS;
use crate::mem::TableMem;
use crate::table::spec::{agrees, low, translates};
use crate::table::{Leaf, PageTable};
use crate::x64::proofs::{lemma_offset, lemma_translation, lemma_walk};
use crate::x64::{Attrs, X64};

verus! {

/// The physical memory that a processor with valid caps addresses fits in what the tables can
/// refer to.
pub proof fn lemma_max_phys(caps: Caps)
    requires
        caps_ok(caps),
    ensures
        max_phys(caps) <= MAX_PHYS,
{
    let m = caps.maxphyaddr;
    assert(1u64 << m <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            13 <= m <= 52,
    ;
}

/// The walked bits of a canonical address: the address itself in the lower half, and the address
/// without its sign extension in the upper half.
pub proof fn lemma_low(x: u64)
    ensures
        x < 0x8000_0000_0000 ==> low(x) == x,
        x >= 0xffff_8000_0000_0000 ==> low(x) == x - 0xffff_0000_0000_0000,
{
    let m = 0xffff_ffff_ffffu64;
    assert(x < 0x8000_0000_0000 ==> x & m == x) by (bit_vector)
        requires
            m == 0xffff_ffff_ffffu64,
    ;
    assert(x >= 0xffff_8000_0000_0000 ==> x & m == sub(x, 0xffff_0000_0000_0000u64)) by (bit_vector)
        requires
            m == 0xffff_ffff_ffffu64,
    ;
}

/// The walked bits of a segment's pages: below 2^47 in the lower half, and from those of the end
/// of the direct map on in the upper half.
pub proof fn lemma_segment(s: Segment, max: u64)
    requires
        segment_ok(s, max),
    ensures
        low(s.virt) == if s.virt < 0x8000_0000_0000 {
            s.virt as int
        } else {
            s.virt - 0xffff_0000_0000_0000
        },
        low(s.virt) + size(s.pages) <= 0x8000_0000_0000 || 0xc000_0000_0000 <= low(s.virt) && low(
            s.virt,
        ) + size(s.pages) <= 0x1_0000_0000_0000,
{
    lemma_low(s.virt);
}

/// For a canonical `x`, its walked bits fall in those of the pages of `s` exactly when it's one
/// of their addresses, at the same distance from the first.
pub proof fn lemma_in_segment(s: Segment, max: u64, x: u64)
    requires
        segment_ok(s, max),
    ensures
        canonical(x) ==> (in_low(s.virt, s.pages, x) <==> in_segment(s, x)),
        in_segment(s, x) ==> canonical(x) && low(x) - low(s.virt) == x - s.virt,
{
    lemma_segment(s, max);
    lemma_low(x);
}

/// The direct map's pages of a range: aligned, in the upper half, below its end.
pub proof fn lemma_range(r: Range, max: u64)
    requires
        range_ok(r, max),
    ensures
        window(r) == DIRECT_BASE + r.phys,
        window(r) % 0x1000 == 0,
        low(window(r)) == 0x8000_0000_0000 + r.phys,
        low(window(r)) + size(r.pages) <= 0xc000_0000_0000,
{
    let p = r.phys;
    assert(add(0xffff_8000_0000_0000u64, p) % 0x1000 == 0) by (bit_vector)
        requires
            p % 0x1000 == 0,
            p < 0x4000_0000_0000,
    ;
    lemma_low(window(r));
}

/// For a canonical `x`, its walked bits fall in those of the direct map's pages of `r` exactly
/// when it's one of their addresses, at the same distance from the first.
pub proof fn lemma_in_range(r: Range, max: u64, x: u64)
    requires
        range_ok(r, max),
    ensures
        canonical(x) ==> (in_low(window(r), r.pages, x) <==> in_range(r, x)),
        in_range(r, x) ==> canonical(x) && low(x) - low(window(r)) == x - window(r),
{
    lemma_range(r, max);
    lemma_low(x);
}

/// The walked bits of segments that are apart are apart.
pub proof fn lemma_apart(a: Segment, b: Segment, max: u64)
    requires
        segment_ok(a, max),
        segment_ok(b, max),
        apart(a.virt, a.pages, b.virt, b.pages),
    ensures
        low(a.virt) + size(a.pages) <= low(b.virt) || low(b.virt) + size(b.pages) <= low(a.virt),
{
    lemma_segment(a, max);
    lemma_segment(b, max);
}

/// The walked bits of a segment are apart from those of the direct map.
pub proof fn lemma_outside(s: Segment, r: Range, max: u64)
    requires
        segment_ok(s, max),
        range_ok(r, max),
    ensures
        low(s.virt) + size(s.pages) <= low(window(r)) || low(window(r)) + size(r.pages) <= low(
            s.virt,
        ),
{
    lemma_segment(s, max);
    lemma_range(r, max);
}

/// In a valid layout, range `c` of the direct map ends before range `d` starts, and so do the
/// walked bits of their pages.
pub proof fn lemma_sorted(direct: Seq<Range>, max: u64, c: int, d: int)
    requires
        forall|k: int| 0 <= k < direct.len() ==> range_ok(#[trigger] direct[k], max),
        forall|k: int| 0 < k < direct.len() ==> sorted(direct[k - 1], #[trigger] direct[k]),
        0 <= c < d < direct.len(),
    ensures
        direct[c].phys + size(direct[c].pages) <= direct[d].phys,
        low(window(direct[c])) + size(direct[c].pages) <= low(window(direct[d])),
    decreases d - c,
{
    assert(sorted(direct[c + 1 - 1], direct[c + 1]));
    if c + 1 < d {
        lemma_sorted(direct, max, c + 1, d);
        assert(range_ok(direct[c + 1], max));
    }
    lemma_range(direct[c], max);
    lemma_range(direct[d], max);
}

/// Before `build` maps segment `i`, nothing maps its pages.
pub proof fn lemma_segment_unmapped(
    view: spec_fn(u64) -> Option<Leaf<Attrs>>,
    segments: Seq<Segment>,
    direct: Seq<Range>,
    caps: Caps,
    i: int,
)
    requires
        valid(segments, direct, caps),
        mapped(view, segments, direct, i, 0),
        0 <= i < segments.len(),
    ensures
        forall|x: u64|
            in_low(segments[i].virt, segments[i].pages, x) ==> #[trigger] view(x) is None,
{
    assert forall|x: u64| in_low(segments[i].virt, segments[i].pages, x) implies #[trigger] view(
        x,
    ) is None by {
        assert forall|a: int| 0 <= a < i implies !in_low(
            #[trigger] segments[a].virt,
            segments[a].pages,
            x,
        ) by {
            lemma_apart(segments[a], segments[i], max_phys(caps));
        }
        assert(!covered(segments, direct, i, 0, x));
    }
}

/// Mapping segment `i` onto its frames, and nothing else, extends `mapped` to it.
pub proof fn lemma_map_segment(
    pre: spec_fn(u64) -> Option<Leaf<Attrs>>,
    post: spec_fn(u64) -> Option<Leaf<Attrs>>,
    segments: Seq<Segment>,
    direct: Seq<Range>,
    caps: Caps,
    i: int,
)
    requires
        valid(segments, direct, caps),
        mapped(pre, segments, direct, i, 0),
        0 <= i < segments.len(),
        forall|x: u64|
            in_low(segments[i].virt, segments[i].pages, x) ==> translates(
                #[trigger] post(x),
                x,
                segments[i].phys + (low(x) - low(segments[i].virt)),
                segment_attrs(segments[i]),
            ),
        forall|x: u64|
            !in_low(segments[i].virt, segments[i].pages, x) ==> #[trigger] post(x) == pre(x),
    ensures
        mapped(post, segments, direct, i + 1, 0),
{
    assert forall|a: int, x: u64|
        0 <= a < i + 1 && in_low(segments[a].virt, segments[a].pages, x) implies translates(
        #[trigger] post(x),
        x,
        segments[a].phys + (low(x) - low(segments[a].virt)),
        segment_attrs(#[trigger] segments[a]),
    ) by {
        if a < i {
            lemma_apart(segments[a], segments[i], max_phys(caps));
        }
    }
    assert forall|x: u64| !covered(segments, direct, i + 1, 0, x) implies #[trigger] post(
        x,
    ) is None by {
        assert(!in_low(segments[i].virt, segments[i].pages, x));
        assert(!covered(segments, direct, i, 0, x));
    }
}

/// Before `build` maps range `k` of the direct map, after every segment, nothing maps its pages.
pub proof fn lemma_range_unmapped(
    view: spec_fn(u64) -> Option<Leaf<Attrs>>,
    segments: Seq<Segment>,
    direct: Seq<Range>,
    caps: Caps,
    k: int,
)
    requires
        valid(segments, direct, caps),
        mapped(view, segments, direct, segments.len() as int, k),
        0 <= k < direct.len(),
    ensures
        forall|x: u64| in_low(window(direct[k]), direct[k].pages, x) ==> #[trigger] view(x) is None,
{
    assert forall|x: u64| in_low(window(direct[k]), direct[k].pages, x) implies #[trigger] view(
        x,
    ) is None by {
        assert forall|a: int| 0 <= a < segments.len() implies !in_low(
            #[trigger] segments[a].virt,
            segments[a].pages,
            x,
        ) by {
            lemma_outside(segments[a], direct[k], max_phys(caps));
        }
        assert forall|c: int| 0 <= c < k implies !in_low(
            window(#[trigger] direct[c]),
            direct[c].pages,
            x,
        ) by {
            lemma_sorted(direct, max_phys(caps), c, k);
        }
        assert(!covered(segments, direct, segments.len() as int, k, x));
    }
}

/// Mapping the direct map's pages of range `k` onto its frames, and nothing else, extends
/// `mapped` to it.
pub proof fn lemma_map_range(
    pre: spec_fn(u64) -> Option<Leaf<Attrs>>,
    post: spec_fn(u64) -> Option<Leaf<Attrs>>,
    segments: Seq<Segment>,
    direct: Seq<Range>,
    caps: Caps,
    k: int,
)
    requires
        valid(segments, direct, caps),
        mapped(pre, segments, direct, segments.len() as int, k),
        0 <= k < direct.len(),
        forall|x: u64|
            in_low(window(direct[k]), direct[k].pages, x) ==> translates(
                #[trigger] post(x),
                x,
                direct[k].phys + (low(x) - low(window(direct[k]))),
                range_attrs(direct[k]),
            ),
        forall|x: u64|
            !in_low(window(direct[k]), direct[k].pages, x) ==> #[trigger] post(x) == pre(x),
    ensures
        mapped(post, segments, direct, segments.len() as int, k + 1),
{
    let n = segments.len() as int;
    assert forall|a: int, x: u64|
        0 <= a < n && in_low(segments[a].virt, segments[a].pages, x) implies translates(
        #[trigger] post(x),
        x,
        segments[a].phys + (low(x) - low(segments[a].virt)),
        segment_attrs(#[trigger] segments[a]),
    ) by {
        lemma_outside(segments[a], direct[k], max_phys(caps));
    }
    assert forall|c: int, x: u64|
        0 <= c < k + 1 && in_low(window(direct[c]), direct[c].pages, x) implies translates(
        #[trigger] post(x),
        x,
        direct[c].phys + (low(x) - low(window(direct[c]))),
        range_attrs(#[trigger] direct[c]),
    ) by {
        if c < k {
            lemma_sorted(direct, max_phys(caps), c, k);
        }
    }
    assert forall|x: u64| !covered(segments, direct, n, k + 1, x) implies #[trigger] post(
        x,
    ) is None by {
        assert(!in_low(window(direct[k]), direct[k].pages, x));
        assert(!covered(segments, direct, n, k, x));
    }
}

/// Once `build` has mapped every segment and range, its tables map the layout.
pub proof fn lemma_maps(
    view: spec_fn(u64) -> Option<Leaf<Attrs>>,
    segments: Seq<Segment>,
    direct: Seq<Range>,
    caps: Caps,
)
    requires
        valid(segments, direct, caps),
        mapped(view, segments, direct, segments.len() as int, direct.len() as int),
    ensures
        maps(view, segments, direct),
{
    let max = max_phys(caps);
    assert forall|i: int, va: u64|
        0 <= i < segments.len() && in_segment(segments[i], va) implies translates(
        #[trigger] view(va),
        va,
        segments[i].phys + (va - segments[i].virt),
        segment_attrs(#[trigger] segments[i]),
    ) by {
        lemma_in_segment(segments[i], max, va);
    }
    assert forall|k: int, va: u64|
        0 <= k < direct.len() && in_range(direct[k], va) implies translates(
        #[trigger] view(va),
        va,
        va - DIRECT_BASE,
        range_attrs(#[trigger] direct[k]),
    ) by {
        lemma_in_range(direct[k], max, va);
    }
    assert forall|va: u64|
        canonical(va) && (forall|i: int|
            0 <= i < segments.len() ==> !in_segment(#[trigger] segments[i], va)) && (forall|k: int|
            0 <= k < direct.len() ==> !in_range(#[trigger] direct[k], va)) implies #[trigger] view(
        va,
    ) is None by {
        assert forall|a: int| 0 <= a < segments.len() implies !in_low(
            #[trigger] segments[a].virt,
            segments[a].pages,
            va,
        ) by {
            lemma_in_segment(segments[a], max, va);
        }
        assert forall|c: int| 0 <= c < direct.len() implies !in_low(
            window(#[trigger] direct[c]),
            direct[c].pages,
            va,
        ) by {
            lemma_in_range(direct[c], max, va);
        }
        assert(!covered(segments, direct, segments.len() as int, direct.len() as int, va));
    }
}

/// The canonical addresses of 4-level paging are those of `canonical`.
pub proof fn lemma_canonical(mode: PagingMode, va: u64)
    requires
        !mode.la57,
    ensures
        is_canonical(mode, va) == canonical(va),
{
    assert((va >> 47u64 == 0 || va >> 47u64 == u64::MAX >> 47u64) == (va < 0x8000_0000_0000 || va
        >= 0xffff_8000_0000_0000)) by (bit_vector);
}

/// Hardware's walk of hv's tables, as `build` returns them, finds what the layout says at every
/// canonical address: in 4-level paging with NXE, with the processor's MAXPHYADDR and 1 GiB pages
/// if the tables may use them, and in any physical memory that holds the tables.
pub proof fn lemma_hw<M: TableMem>(
    t: &PageTable<X64, M>,
    segments: Seq<Segment>,
    direct: Seq<Range>,
    caps: Caps,
    pm: PhysMem,
    mode: PagingMode,
    va: u64,
)
    requires
        valid(segments, direct, caps),
        t.wf(),
        t.spec_levels() == 4,
        t.spec_max_leaf() == if caps.page_1g {
            3u64
        } else {
            2u64
        },
        t.spec_max_phys() == max_phys(caps),
        maps(t@, segments, direct),
        agrees(pm, t.contents()),
        !mode.la57,
        mode.nxe,
        mode.maxphyaddr == caps.maxphyaddr,
        caps.page_1g ==> mode.page_1g,
        canonical(va),
    ensures
        hw_maps(walk(pm, mode, t.spec_root(), va), segments, direct, va),
{
    lemma_max_phys(caps);
    lemma_canonical(mode, va);
    lemma_walk(t, pm, mode, va);
    t.lemma_leaf(va);
    if let Some(leaf) = t@(va) {
        lemma_translation(leaf);
        lemma_offset(leaf.level as nat, va);
        if exists|i: int| 0 <= i < segments.len() && in_segment(#[trigger] segments[i], va) {
            let i = choose|i: int|
                0 <= i < segments.len() && in_segment(#[trigger] segments[i], va);
            assert(translates(
                t@(va),
                va,
                segments[i].phys + (va - segments[i].virt),
                segment_attrs(segments[i]),
            ));
        } else if exists|k: int| 0 <= k < direct.len() && in_range(#[trigger] direct[k], va) {
            let k = choose|k: int| 0 <= k < direct.len() && in_range(#[trigger] direct[k], va);
            assert(translates(t@(va), va, va - DIRECT_BASE, range_attrs(direct[k])));
        }
    }
}

/// hv's protections, as hardware applies them: every translation in hv's tables is
/// supervisor-only, none is both writable and executable, and only those of hv's executable
/// segments are executable.
pub proof fn lemma_protections(
    result: WalkResult,
    segments: Seq<Segment>,
    direct: Seq<Range>,
    va: u64,
)
    requires
        hw_maps(result, segments, direct, va),
    ensures
        result matches WalkResult::Translated(tr) ==> {
            &&& !tr.rights.user
            &&& tr.rights.writable ==> tr.rights.execute_disable
            &&& !tr.rights.execute_disable ==> exists|i: int|
                0 <= i < segments.len() && in_segment(#[trigger] segments[i], va)
                    && segments[i].access is ReadExecute
        },
{
}

/// No frame that hv's tables map executable is also mapped writable, at any address: if
/// hardware's translation `code` of `x` is executable and `data` of `w` is writable, they reach
/// different frames, for a layout that `check` accepts. So W^X holds across aliases too, the
/// direct map's included.
pub proof fn lemma_no_writable_alias(
    code: WalkResult,
    data: WalkResult,
    segments: Seq<Segment>,
    direct: Seq<Range>,
    caps: Caps,
    x: u64,
    w: u64,
)
    requires
        valid(segments, direct, caps),
        hw_maps(code, segments, direct, x),
        hw_maps(data, segments, direct, w),
        code matches WalkResult::Translated(c) && !c.rights.execute_disable,
        data matches WalkResult::Translated(d) && d.rights.writable,
    ensures
        (code->Translated_0.page + code->Translated_0.size.offset(x)) / 0x1000 != (
        data->Translated_0.page + data->Translated_0.size.offset(w)) / 0x1000,
{
    let c = code->Translated_0;
    let d = data->Translated_0;
    let max = max_phys(caps);
    assert(!exists|k: int|
        0 <= k < direct.len() && in_range(#[trigger] direct[k], x) && hw_translates(
            c,
            x,
            x - DIRECT_BASE,
            range_attrs(direct[k]),
        ));
    let i = choose|i: int|
        0 <= i < segments.len() && in_segment(#[trigger] segments[i], x) && hw_translates(
            c,
            x,
            segments[i].phys + (x - segments[i].virt),
            segment_attrs(segments[i]),
        );
    let s = segments[i];
    assert(segment_ok(s, max));
    if exists|j: int|
        0 <= j < segments.len() && in_segment(#[trigger] segments[j], w) && hw_translates(
            d,
            w,
            segments[j].phys + (w - segments[j].virt),
            segment_attrs(segments[j]),
        ) {
        let j = choose|j: int|
            0 <= j < segments.len() && in_segment(#[trigger] segments[j], w) && hw_translates(
                d,
                w,
                segments[j].phys + (w - segments[j].virt),
                segment_attrs(segments[j]),
            );
        let t = segments[j];
        assert(segment_ok(t, max));
        assert(no_writable_alias(s, t));
        lemma_frames_apart(
            s.phys,
            s.pages,
            t.phys,
            t.pages,
            s.phys + (x - s.virt),
            t.phys + (w - t.virt),
        );
    } else {
        let k = choose|k: int|
            0 <= k < direct.len() && in_range(#[trigger] direct[k], w) && hw_translates(
                d,
                w,
                w - DIRECT_BASE,
                range_attrs(direct[k]),
            );
        let r = direct[k];
        assert(range_ok(r, max));
        assert(no_direct_alias(s, r));
        lemma_frames_apart(
            s.phys,
            s.pages,
            r.phys,
            r.pages,
            s.phys + (x - s.virt),
            w - DIRECT_BASE,
        );
    }
}

/// An address in the 4 KiB pages from `a` and one in those from `b`, `a_pages` and `b_pages` of
/// them, lie in different frames when the pages are aligned and apart.
proof fn lemma_frames_apart(a: u64, a_pages: u64, b: u64, b_pages: u64, x: int, y: int)
    requires
        a % 0x1000 == 0,
        b % 0x1000 == 0,
        a <= x < a + size(a_pages),
        b <= y < b + size(b_pages),
        apart(a, a_pages, b, b_pages),
    ensures
        x / 0x1000 != y / 0x1000,
{
    if a + size(a_pages) <= b {
        assert(x / 0x1000 < y / 0x1000) by (nonlinear_arith)
            requires
                0 <= x < b,
                b <= y,
                b % 0x1000 == 0,
        ;
    } else {
        assert(y / 0x1000 < x / 0x1000) by (nonlinear_arith)
            requires
                0 <= y < a,
                a <= x,
                a % 0x1000 == 0,
        ;
    }
}

} // verus!
