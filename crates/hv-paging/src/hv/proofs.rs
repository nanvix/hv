// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about hv's address space: where the walked bits of its addresses lie, and how mapping
//! its segments and the direct map's ranges one after the other comes to `maps`.

use vstd::prelude::*;

use super::spec::*;
use super::{Caps, DIRECT_BASE, Range, Segment};
use crate::format::MAX_PHYS;
use crate::table::Leaf;
use crate::table::spec::{low, translates};
use crate::x64::Attrs;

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

} // verus!
