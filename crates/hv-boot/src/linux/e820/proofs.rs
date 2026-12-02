// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why merging touching regions of one kind keeps the map's meaning, and why writing an entry
//! leaves the others intact.

use vstd::prelude::*;

use super::spec::{canonical, code, entry, has, same, sorted};
use super::{ENTRY_SIZE, Kind, Region};
use crate::bytes::proofs::{lemma_unchanged_u32, lemma_unchanged_u64};
use crate::bytes::spec::unchanged;

verus! {

/// The invariant of [`super::build`] before region `i`: `map` is the canonical map of the first
/// `i` regions, and it ends where they do. It's closed, so the loop doesn't see the quantifiers.
pub closed spec fn merged(map: Seq<Region>, regions: Seq<Region>, i: int) -> bool {
    &&& sorted(regions)
    &&& 0 <= i <= regions.len()
    &&& canonical(map)
    &&& same(map, regions.subrange(0, i))
    &&& i > 0 ==> map.len() > 0 && map.last().end == regions[i - 1].end
    &&& i == 0 ==> map.len() == 0
}

/// Region `r` continues the last entry of `map`: it starts where the entry ends, with its kind.
pub open spec fn continues(map: Seq<Region>, r: Region) -> bool {
    map.len() > 0 && map.last().end == r.start && map.last().kind == r.kind
}

/// The last entry of `map` extended over `r`.
pub open spec fn extended(map: Seq<Region>, r: Region) -> Seq<Region> {
    map.update(map.len() - 1, Region { start: map.last().start, end: r.end, kind: r.kind })
}

/// Each kind has its own number.
pub proof fn lemma_code_injective(a: Kind, b: Kind)
    ensures
        (code(a) == code(b)) == (a == b),
{
}

/// The empty map merges no regions.
pub proof fn lemma_start(regions: Seq<Region>)
    requires
        sorted(regions),
    ensures
        merged(Seq::empty(), regions, 0),
{
    assert forall|a: int, k: Kind|
        #![trigger has(Seq::<Region>::empty(), a, k)]
        #![trigger has(regions.subrange(0, 0), a, k)]
        has(Seq::<Region>::empty(), a, k) == has(regions.subrange(0, 0), a, k) by {}
}

/// Once every region is merged, the map is canonical and gives every address what the regions do.
pub proof fn lemma_end(map: Seq<Region>, regions: Seq<Region>)
    requires
        merged(map, regions, regions.len() as int),
    ensures
        canonical(map),
        same(map, regions),
{
    assert(regions.subrange(0, regions.len() as int) =~= regions);
}

/// Appending `x` adds exactly what `x` gives to what `s` gives.
proof fn lemma_has_push(s: Seq<Region>, x: Region)
    ensures
        forall|a: int, k: Kind| #[trigger] has(s.push(x), a, k) == (has(s, a, k) || x.has(a, k)),
{
    assert forall|a: int, k: Kind| #[trigger]
        has(s.push(x), a, k) == (has(s, a, k) || x.has(a, k)) by {
        if has(s.push(x), a, k) {
            let j = choose|j: int| 0 <= j < s.push(x).len() && #[trigger] s.push(x)[j].has(a, k);
            if j < s.len() {
                assert(s[j].has(a, k));
            }
        }
        if has(s, a, k) {
            let j = choose|j: int| 0 <= j < s.len() && #[trigger] s[j].has(a, k);
            assert(s.push(x)[j].has(a, k));
        }
        if x.has(a, k) {
            assert(s.push(x)[s.len() as int].has(a, k));
        }
    }
}

/// `next`, which gives what `map` and region `i` give, merges the first `i + 1` regions.
proof fn lemma_same_next(map: Seq<Region>, next: Seq<Region>, regions: Seq<Region>, i: int)
    requires
        merged(map, regions, i),
        i < regions.len(),
        forall|a: int, k: Kind| #[trigger]
            has(next, a, k) == (has(map, a, k) || regions[i].has(a, k)),
    ensures
        same(next, regions.subrange(0, i + 1)),
{
    assert(regions.subrange(0, i + 1) =~= regions.subrange(0, i).push(regions[i]));
    lemma_has_push(regions.subrange(0, i), regions[i]);
}

/// Appending region `i`, which doesn't continue the map, keeps the invariant.
pub proof fn lemma_push(map: Seq<Region>, regions: Seq<Region>, i: int)
    requires
        merged(map, regions, i),
        i < regions.len(),
        !continues(map, regions[i]),
    ensures
        merged(map.push(regions[i]), regions, i + 1),
{
    let r = regions[i];
    let next = map.push(r);
    assert(r.start < r.end);
    if map.len() > 0 {
        assert(regions[i - 1].end <= r.start);
        assert forall|j: int| 0 <= j < map.len() implies #[trigger] map[j].end <= r.start by {
            if j < map.len() - 1 {
                assert(map[j].end <= map[map.len() - 1].start);
            }
        }
    }
    assert forall|j: int| 0 <= j < next.len() implies #[trigger] next[j].start < next[j].end by {
        if j < map.len() {
            assert(map[j].start < map[j].end);
        }
    }
    assert forall|j: int, l: int|
        #![trigger next[j], next[l]]
        0 <= j < l < next.len() implies next[j].end <= next[l].start by {
        if l < map.len() {
            assert(map[j].end <= map[l].start);
        } else {
            assert(map[j].end <= r.start);
        }
    }
    assert forall|j: int| 0 <= j < next.len() - 1 implies #[trigger] next[j].end < next[j + 1].start
        || next[j].kind != next[j + 1].kind by {
        if j < map.len() - 1 {
            assert(map[j].end < map[j + 1].start || map[j].kind != map[j + 1].kind);
        }
    }
    lemma_has_push(map, r);
    lemma_same_next(map, next, regions, i);
}

/// Extending the last entry over region `i`, which continues it, keeps the invariant.
pub proof fn lemma_extend(map: Seq<Region>, regions: Seq<Region>, i: int)
    requires
        merged(map, regions, i),
        i < regions.len(),
        continues(map, regions[i]),
    ensures
        merged(extended(map, regions[i]), regions, i + 1),
{
    lemma_extend_canonical(map, regions[i]);
    lemma_extend_same(map, regions, i);
}

/// The extended map is still canonical.
proof fn lemma_extend_canonical(map: Seq<Region>, r: Region)
    requires
        canonical(map),
        continues(map, r),
        r.start < r.end,
    ensures
        canonical(extended(map, r)),
{
    let next = extended(map, r);
    assert forall|j: int| 0 <= j < next.len() implies #[trigger] next[j].start < next[j].end by {
        assert(map[j].start < map[j].end);
    }
    assert forall|j: int, l: int|
        #![trigger next[j], next[l]]
        0 <= j < l < next.len() implies next[j].end <= next[l].start by {
        assert(map[j].end <= map[l].start);
    }
    assert forall|j: int| 0 <= j < next.len() - 1 implies #[trigger] next[j].end < next[j + 1].start
        || next[j].kind != next[j + 1].kind by {
        assert(map[j].end < map[j + 1].start || map[j].kind != map[j + 1].kind);
    }
}

/// The extended map gives what the first `i + 1` regions give.
proof fn lemma_extend_same(map: Seq<Region>, regions: Seq<Region>, i: int)
    requires
        merged(map, regions, i),
        i < regions.len(),
        continues(map, regions[i]),
    ensures
        same(extended(map, regions[i]), regions.subrange(0, i + 1)),
{
    let r = regions[i];
    let last = map.last();
    let joined = Region { start: last.start, end: r.end, kind: r.kind };
    let next = extended(map, r);
    let init = map.drop_last();
    assert(map =~= init.push(last));
    assert(next =~= init.push(joined));
    lemma_has_push(init, last);
    lemma_has_push(init, joined);
    assert forall|a: int, k: Kind| #[trigger]
        has(next, a, k) == (has(map, a, k) || r.has(a, k)) by {
        assert(joined.has(a, k) == (last.has(a, k) || r.has(a, k)));
    }
    lemma_same_next(map, next, regions, i);
}

/// Entry `k` of a run of entries ends at or before entry `j` starts, and both end within the
/// run's `n` entries.
pub proof fn lemma_offsets(k: int, j: int, n: int)
    requires
        0 <= k < j <= n,
    ensures
        k * ENTRY_SIZE + ENTRY_SIZE <= j * ENTRY_SIZE <= n * ENTRY_SIZE,
{
    assert(k * ENTRY_SIZE + ENTRY_SIZE <= j * ENTRY_SIZE <= n * ENTRY_SIZE) by (nonlinear_arith)
        requires
            0 <= k < j <= n,
            ENTRY_SIZE == 20,
    ;
}

/// An entry that a write of `n` bytes at `off` doesn't touch still describes its region.
pub proof fn lemma_entry_unchanged(old: Seq<u8>, new: Seq<u8>, off: int, n: int, at: int, r: Region)
    requires
        unchanged(old, new, off, n),
        0 <= at,
        at + ENTRY_SIZE <= old.len(),
        at + ENTRY_SIZE <= off || off + n <= at,
        entry(old, at, r),
    ensures
        entry(new, at, r),
{
    lemma_unchanged_u64(old, new, off, n, at);
    lemma_unchanged_u64(old, new, off, n, at + 8);
    lemma_unchanged_u32(old, new, off, n, at + 16);
}

} // verus!
