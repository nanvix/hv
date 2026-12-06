// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why an overlay's pieces are sorted and give each address the right kind, what a sequence of
//! overlays gives each address, and why an omission's pieces leave the hole a gap.

use vstd::prelude::*;

use super::spec::{after, before, covered, overlaid};
use crate::linux::e820::spec::{has, sorted};
use crate::linux::e820::{Kind, Region};

verus! {

/// Every region from `p` on starts at or after `r` does, and every region from `q` on ends
/// after `r` does.
proof fn lemma_sides(map: Seq<Region>, r: Region, p: int, q: int)
    requires
        sorted(map),
        0 <= p <= map.len(),
        0 <= q <= map.len(),
        p < map.len() ==> map[p].start >= r.start,
        q < map.len() ==> map[q].end > r.end,
    ensures
        forall|t: int| p <= t < map.len() ==> #[trigger] map[t].start >= r.start,
        forall|t: int| q <= t < map.len() ==> #[trigger] map[t].end > r.end,
{
    assert forall|t: int| p <= t < map.len() implies #[trigger] map[t].start >= r.start by {
        if t > p {
            assert(map[p].end <= map[t].start);
            assert(map[p].start < map[p].end);
        }
    }
    assert forall|t: int| q <= t < map.len() implies #[trigger] map[t].end > r.end by {
        if t > q {
            assert(map[q].end <= map[t].start);
            assert(map[t].start < map[t].end);
        }
    }
}

/// The pieces give the address `a` the kind `k` exactly when `r` does, inside `r`, or `map`
/// does, outside it.
proof fn lemma_has(map: Seq<Region>, r: Region, out: Seq<Region>, p: int, q: int, a: int, k: Kind)
    requires
        sorted(map),
        r.start < r.end,
        0 <= p <= map.len(),
        0 <= q <= map.len(),
        forall|t: int| 0 <= t < q ==> #[trigger] map[t].end <= r.end,
        forall|t: int| 0 <= t < p ==> #[trigger] map[t].start < r.start,
        forall|t: int| p <= t < map.len() ==> #[trigger] map[t].start >= r.start,
        forall|t: int| q <= t < map.len() ==> #[trigger] map[t].end > r.end,
        out.len() == p + 1 + (map.len() - q),
        out[p] == r,
        forall|t: int| 0 <= t < p ==> #[trigger] out[t] == before(map[t], r),
        forall|t: int| q <= t < map.len() ==> #[trigger] out[p + 1 + t - q] == after(map[t], r),
    ensures
        has(out, a, k) == if r.start <= a < r.end {
            k == r.kind
        } else {
            has(map, a, k)
        },
{
    if has(out, a, k) {
        let i = choose|i: int| 0 <= i < out.len() && #[trigger] out[i].has(a, k);
        if i < p {
            assert(out[i] == before(map[i], r));
            assert(map[i].has(a, k));
        } else if i > p {
            let t = i - p - 1 + q;
            assert(out[p + 1 + t - q] == after(map[t], r));
            assert(map[t].has(a, k));
        }
    }
    if r.start <= a < r.end && k == r.kind {
        assert(out[p].has(a, k));
    }
    if !(r.start <= a < r.end) && has(map, a, k) {
        let t = choose|t: int| 0 <= t < map.len() && #[trigger] map[t].has(a, k);
        if a < r.start {
            assert(out[t] == before(map[t], r));
            assert(out[t].has(a, k));
        } else {
            assert(out[p + 1 + t - q] == after(map[t], r));
            assert(out[p + 1 + t - q].has(a, k));
        }
    }
}

/// What the loops of [`super::overlay`] leave is sorted, and gives each address inside `r` the
/// kind of `r`, and each address outside it the kind that `map` gives it.
pub proof fn lemma_overlay(map: Seq<Region>, r: Region, out: Seq<Region>, p: int, q: int)
    requires
        sorted(map),
        r.start < r.end,
        0 <= p <= map.len(),
        0 <= q <= map.len(),
        forall|t: int| 0 <= t < q ==> #[trigger] map[t].end <= r.end,
        q < map.len() ==> map[q].end > r.end,
        forall|t: int| 0 <= t < p ==> #[trigger] map[t].start < r.start,
        p < map.len() ==> map[p].start >= r.start,
        out.len() == p + 1 + (map.len() - q),
        out[p] == r,
        forall|t: int| 0 <= t < p ==> #[trigger] out[t] == before(map[t], r),
        forall|t: int| q <= t < map.len() ==> #[trigger] out[p + 1 + t - q] == after(map[t], r),
    ensures
        sorted(out),
        forall|a: int, k: Kind|
            #![trigger has(out, a, k)]
            #![trigger has(map, a, k)]
            has(out, a, k) == if r.start <= a < r.end {
                k == r.kind
            } else {
                has(map, a, k)
            },
{
    lemma_sides(map, r, p, q);
    assert forall|i: int| 0 <= i < out.len() implies #[trigger] out[i].start < out[i].end by {
        if i < p {
            assert(out[i] == before(map[i], r));
            assert(map[i].start < map[i].end);
        } else if i > p {
            let t = i - p - 1 + q;
            assert(out[p + 1 + t - q] == after(map[t], r));
            assert(map[t].start < map[t].end);
        }
    }
    assert forall|i: int, j: int|
        #![trigger out[i], out[j]]
        0 <= i < j < out.len() implies out[i].end <= out[j].start by {
        if i < p {
            assert(out[i] == before(map[i], r));
        }
        if j < p {
            assert(out[j] == before(map[j], r));
            assert(map[i].end <= map[j].start);
        }
        if i > p {
            let s = i - p - 1 + q;
            assert(out[p + 1 + s - q] == after(map[s], r));
        }
        if j > p {
            let t = j - p - 1 + q;
            assert(out[p + 1 + t - q] == after(map[t], r));
            if i > p {
                let s = i - p - 1 + q;
                assert(map[s].end <= map[t].start);
            }
        }
    }
    assert forall|a: int, k: Kind|
        #![trigger has(out, a, k)]
        #![trigger has(map, a, k)]
        has(out, a, k) == if r.start <= a < r.end {
            k == r.kind
        } else {
            has(map, a, k)
        } by {
        lemma_has(map, r, out, p, q, a, k);
    }
}

/// The pieces that [`super::omit`] keeps give the address `a` the kind `k` exactly when `map`
/// does, outside the hole `r`, and never inside it.
proof fn lemma_has_omitted(
    map: Seq<Region>,
    r: Region,
    out: Seq<Region>,
    p: int,
    q: int,
    a: int,
    k: Kind,
)
    requires
        0 <= p <= map.len(),
        0 <= q <= map.len(),
        forall|t: int| 0 <= t < q ==> #[trigger] map[t].end <= r.end,
        forall|t: int| 0 <= t < p ==> #[trigger] map[t].start < r.start,
        forall|t: int| p <= t < map.len() ==> #[trigger] map[t].start >= r.start,
        forall|t: int| q <= t < map.len() ==> #[trigger] map[t].end > r.end,
        out.len() == p + (map.len() - q),
        forall|t: int| 0 <= t < p ==> #[trigger] out[t] == before(map[t], r),
        forall|t: int| q <= t < map.len() ==> #[trigger] out[p + t - q] == after(map[t], r),
    ensures
        has(out, a, k) == (!(r.start <= a < r.end) && has(map, a, k)),
{
    if has(out, a, k) {
        let i = choose|i: int| 0 <= i < out.len() && #[trigger] out[i].has(a, k);
        if i < p {
            assert(out[i] == before(map[i], r));
            assert(map[i].has(a, k));
        } else {
            let t = i - p + q;
            assert(out[p + t - q] == after(map[t], r));
            assert(map[t].has(a, k));
        }
    }
    if !(r.start <= a < r.end) && has(map, a, k) {
        let t = choose|t: int| 0 <= t < map.len() && #[trigger] map[t].has(a, k);
        if a < r.start {
            assert(out[t] == before(map[t], r));
            assert(out[t].has(a, k));
        } else {
            assert(out[p + t - q] == after(map[t], r));
            assert(out[p + t - q].has(a, k));
        }
    }
}

/// What the loops of [`super::omit`] leave is sorted, and gives each address outside the hole `r`
/// the kind that `map` gives it, and each address inside it none.
pub proof fn lemma_omit(map: Seq<Region>, r: Region, out: Seq<Region>, p: int, q: int)
    requires
        sorted(map),
        r.start < r.end,
        0 <= p <= map.len(),
        0 <= q <= map.len(),
        forall|t: int| 0 <= t < q ==> #[trigger] map[t].end <= r.end,
        q < map.len() ==> map[q].end > r.end,
        forall|t: int| 0 <= t < p ==> #[trigger] map[t].start < r.start,
        p < map.len() ==> map[p].start >= r.start,
        out.len() == p + (map.len() - q),
        forall|t: int| 0 <= t < p ==> #[trigger] out[t] == before(map[t], r),
        forall|t: int| q <= t < map.len() ==> #[trigger] out[p + t - q] == after(map[t], r),
    ensures
        sorted(out),
        forall|a: int, k: Kind|
            #![trigger has(out, a, k)]
            #![trigger has(map, a, k)]
            has(out, a, k) == (!(r.start <= a < r.end) && has(map, a, k)),
{
    lemma_sides(map, r, p, q);
    assert forall|i: int| 0 <= i < out.len() implies #[trigger] out[i].start < out[i].end by {
        if i < p {
            assert(out[i] == before(map[i], r));
            assert(map[i].start < map[i].end);
        } else {
            let t = i - p + q;
            assert(out[p + t - q] == after(map[t], r));
            assert(map[t].start < map[t].end);
        }
    }
    assert forall|i: int, j: int|
        #![trigger out[i], out[j]]
        0 <= i < j < out.len() implies out[i].end <= out[j].start by {
        if i < p {
            assert(out[i] == before(map[i], r));
        }
        if j < p {
            assert(out[j] == before(map[j], r));
            assert(map[i].end <= map[j].start);
        }
        if i >= p {
            let s = i - p + q;
            assert(out[p + s - q] == after(map[s], r));
        }
        if j >= p {
            let t = j - p + q;
            assert(out[p + t - q] == after(map[t], r));
            if i >= p {
                let s = i - p + q;
                assert(map[s].end <= map[t].start);
            }
        }
    }
    assert forall|a: int, k: Kind|
        #![trigger has(out, a, k)]
        #![trigger has(map, a, k)]
        has(out, a, k) == (!(r.start <= a < r.end) && has(map, a, k)) by {
        lemma_has_omitted(map, r, out, p, q, a, k);
    }
}

/// One more overlay: the first `i + 1` regions of `rs` give `a` the kind of region `i` if it
/// holds `a`, and otherwise the kind that the first `i` give it.
pub proof fn lemma_overlaid_step(map: Seq<Region>, rs: Seq<Region>, i: int)
    requires
        0 <= i < rs.len(),
    ensures
        forall|a: int, k: Kind|
            #![trigger overlaid(map, rs.subrange(0, i + 1), a, k)]
            overlaid(map, rs.subrange(0, i + 1), a, k) == if rs[i].start <= a < rs[i].end {
                k == rs[i].kind
            } else {
                overlaid(map, rs.subrange(0, i), a, k)
            },
{
    assert(rs.subrange(0, i + 1).drop_last() =~= rs.subrange(0, i));
}

/// When no region of `rs` has the kind `k`, the overlays give the address `a` that kind exactly
/// when `map` does and no region of `rs` holds `a`: for example, they never make RAM.
pub proof fn lemma_kept(map: Seq<Region>, rs: Seq<Region>, a: int, k: Kind)
    requires
        forall|i: int| 0 <= i < rs.len() ==> #[trigger] rs[i].kind != k,
    ensures
        overlaid(map, rs, a, k) == (has(map, a, k) && !covered(rs, a)),
    decreases rs.len(),
{
    if rs.len() > 0 {
        let last = rs.len() - 1;
        let rest = rs.drop_last();
        if rs[last].start <= a < rs[last].end {
            assert(covered(rs, a));
        } else {
            lemma_kept(map, rest, a, k);
            if covered(rs, a) {
                let i = choose|i: int|
                    #![trigger rs[i]]
                    0 <= i < rs.len() && rs[i].start <= a < rs[i].end;
                assert(rest[i] == rs[i]);
            }
            if covered(rest, a) {
                let i = choose|i: int|
                    #![trigger rest[i]]
                    0 <= i < rest.len() && rest[i].start <= a < rest[i].end;
                assert(rs[i] == rest[i]);
            }
        }
    }
}

} // verus!
