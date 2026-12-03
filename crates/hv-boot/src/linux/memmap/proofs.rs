// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why `restrict`'s pieces are sorted and give each address the kind that the spec says.

use vstd::prelude::*;

use super::spec::{owned, piece_kind, ram_kind, restricted};
use crate::linux::e820::spec::{has, sorted};
use crate::linux::e820::{Kind, Region};
use crate::linux::layout::spec::ascending;
use crate::linux::place::Span;

verus! {

/// `s` with `r` pushed gives an address a kind exactly where `s` or `r` does.
pub proof fn lemma_push(s: Seq<Region>, r: Region, a: int, k: Kind)
    ensures
        has(s.push(r), a, k) == (has(s, a, k) || r.has(a, k)),
{
    let t = s.push(r);
    if has(s, a, k) {
        let i = choose|i: int| 0 <= i < s.len() && #[trigger] s[i].has(a, k);
        assert(t[i] == s[i]);
        assert(t[i].has(a, k));
    }
    if r.has(a, k) {
        assert(t[s.len() as int] == r);
        assert(t[s.len() as int].has(a, k));
    }
    if has(t, a, k) {
        let i = choose|i: int| 0 <= i < t.len() && #[trigger] t[i].has(a, k);
        if i < s.len() {
            assert(s[i] == t[i]);
            assert(s[i].has(a, k));
        }
    }
}

/// `s` followed by `p` gives an address a kind exactly where `s` or `p` does.
pub proof fn lemma_append(s: Seq<Region>, p: Seq<Region>, a: int, k: Kind)
    ensures
        has(s + p, a, k) == (has(s, a, k) || has(p, a, k)),
{
    let t = s + p;
    if has(s, a, k) {
        let i = choose|i: int| 0 <= i < s.len() && #[trigger] s[i].has(a, k);
        assert(t[i] == s[i]);
        assert(t[i].has(a, k));
    }
    if has(p, a, k) {
        let i = choose|i: int| 0 <= i < p.len() && #[trigger] p[i].has(a, k);
        assert(t[s.len() + i] == p[i]);
        assert(t[s.len() + i].has(a, k));
    }
    if has(t, a, k) {
        let i = choose|i: int| 0 <= i < t.len() && #[trigger] t[i].has(a, k);
        if i < s.len() {
            assert(s[i] == t[i]);
            assert(s[i].has(a, k));
        } else {
            assert(p[i - s.len()] == t[i]);
            assert(p[i - s.len()].has(a, k));
        }
    }
}

/// No region of `s`, which all end at or before `x`, holds an address from `x` on.
pub proof fn lemma_before(s: Seq<Region>, x: int, a: int, k: Kind)
    requires
        forall|t: int| 0 <= t < s.len() ==> #[trigger] s[t].end <= x,
        x <= a,
    ensures
        !(has(s, a, k)),
{
    if has(s, a, k) {
        let i = choose|i: int| 0 <= i < s.len() && #[trigger] s[i].has(a, k);
        assert(s[i].end <= x);
    }
}

/// Pushing a nonempty region that starts where `s`'s regions have ended keeps `s` sorted.
pub proof fn lemma_sorted_push(s: Seq<Region>, r: Region)
    requires
        sorted(s),
        forall|t: int| 0 <= t < s.len() ==> #[trigger] s[t].end <= r.start,
        r.start < r.end,
    ensures
        sorted(s.push(r)),
{
    let t = s.push(r);
    assert forall|x: int| 0 <= x < t.len() implies #[trigger] t[x].start < t[x].end by {
        if x < s.len() {
            assert(t[x] == s[x]);
        }
    }
    assert forall|x: int, y: int| #![trigger t[x], t[y]] 0 <= x < y < t.len() implies t[x].end
        <= t[y].start by {
        assert(t[x] == s[x]);
        if y < s.len() {
            assert(t[y] == s[y]);
        }
    }
}

/// Every address from `cursor` to `end` has the kind of the piece there: RAM if the piece lies
/// in span `j`, the first span of `own` that ends past `cursor`, and reserved if it lies before
/// span `j`, or past the last span.
pub proof fn lemma_piece(own: Seq<Span>, j: int, cursor: int, end: int, ram: bool)
    requires
        ascending(own),
        forall|t: int| 0 <= t < own.len() ==> #[trigger] own[t].start < own[t].end,
        0 <= j <= own.len(),
        forall|t: int| 0 <= t < j ==> #[trigger] own[t].end <= cursor,
        ram ==> j < own.len() && own[j].start <= cursor && end <= own[j].end,
        !ram ==> (j < own.len() ==> cursor < own[j].start && end <= own[j].start),
    ensures
        forall|a: int|
            cursor <= a < end ==> #[trigger] ram_kind(own, a) == if ram {
                Kind::Ram
            } else {
                Kind::Reserved
            },
{
    assert forall|a: int| cursor <= a < end implies #[trigger] ram_kind(own, a) == if ram {
        Kind::Ram
    } else {
        Kind::Reserved
    } by {
        if ram {
            assert(own[j].start <= a < own[j].end);
        } else if owned(own, a) {
            let t = choose|t: int|
                #![trigger own[t]]
                0 <= t < own.len() && own[t].start <= a < own[t].end;
            if t > j {
                assert(own[j].end <= own[t].start);
            }
        }
    }
}

/// Appending the pieces of `map`'s region `i` to `out`, which holds the pieces of the regions
/// before it, keeps `out` sorted, and gives it the kinds of `map`'s first `i + 1` regions with
/// their RAM narrowed to `own`.
pub proof fn lemma_step(
    map: Seq<Region>,
    own: Seq<Span>,
    i: int,
    out: Seq<Region>,
    pieces: Seq<Region>,
)
    requires
        sorted(map),
        0 <= i < map.len(),
        sorted(out),
        forall|t: int| 0 <= t < out.len() ==> #[trigger] out[t].end <= map[i].start,
        forall|a: int, k: Kind|
            #![trigger has(out, a, k)]
            has(out, a, k) == restricted(map.subrange(0, i), own, a, k),
        sorted(pieces),
        forall|t: int|
            0 <= t < pieces.len() ==> map[i].start <= #[trigger] pieces[t].start && pieces[t].end
                <= map[i].end,
        forall|a: int, k: Kind|
            #![trigger has(pieces, a, k)]
            map[i].start <= a < map[i].end ==> (has(pieces, a, k) == (k == piece_kind(
                map[i],
                own,
                a,
            ))),
    ensures
        sorted(out + pieces),
        i + 1 < map.len() ==> forall|t: int|
            0 <= t < (out + pieces).len() ==> #[trigger] (out + pieces)[t].end <= map[i + 1].start,
        forall|a: int, k: Kind|
            #![trigger has(out + pieces, a, k)]
            has(out + pieces, a, k) == restricted(map.subrange(0, i + 1), own, a, k),
{
    let m = map[i];
    let t = out + pieces;
    let prev = map.subrange(0, i);
    let next = map.subrange(0, i + 1);
    assert(next =~= prev.push(m));
    assert forall|x: int| 0 <= x < prev.len() implies #[trigger] prev[x].end <= m.start by {
        assert(map[x].end <= map[i].start);
    }
    assert forall|x: int| 0 <= x < t.len() implies #[trigger] t[x].start < t[x].end by {
        if x < out.len() {
            assert(t[x] == out[x]);
        } else {
            assert(t[x] == pieces[x - out.len()]);
        }
    }
    assert forall|x: int, y: int| #![trigger t[x], t[y]] 0 <= x < y < t.len() implies t[x].end
        <= t[y].start by {
        if y < out.len() {
            assert(t[x] == out[x] && t[y] == out[y]);
        } else if x >= out.len() {
            assert(t[x] == pieces[x - out.len()] && t[y] == pieces[y - out.len()]);
        } else {
            assert(t[x] == out[x] && t[y] == pieces[y - out.len()]);
        }
    }
    if i + 1 < map.len() {
        assert(map[i].end <= map[i + 1].start);
        assert forall|x: int| 0 <= x < t.len() implies #[trigger] t[x].end <= map[i + 1].start by {
            if x < out.len() {
                assert(t[x] == out[x]);
            } else {
                assert(t[x] == pieces[x - out.len()]);
            }
        }
    }
    assert forall|a: int, k: Kind|
        #![trigger has(t, a, k)]
        has(t, a, k) == restricted(next, own, a, k) by {
        lemma_append(out, pieces, a, k);
        lemma_push(prev, m, a, k);
        lemma_push(prev, m, a, Kind::Ram);
        if m.start <= a < m.end {
            lemma_before(out, m.start as int, a, k);
            lemma_before(prev, m.start as int, a, k);
            lemma_before(prev, m.start as int, a, Kind::Ram);
        } else if has(pieces, a, k) {
            let x = choose|x: int| 0 <= x < pieces.len() && #[trigger] pieces[x].has(a, k);
            assert(m.start <= pieces[x].start && pieces[x].end <= m.end);
        }
    }
}

} // verus!
