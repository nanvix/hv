// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Giving a range of a memory map one kind, as hv does when it reserves what the root mustn't use
//! as RAM in the map it builds from the memory's owners: the RMRRs, the pages of the root's ACPI
//! view, and hv's EFI tables. And leaving a range out of the map, as hv does with hv-ctl's
//! register window, which a host bridge's window holds (docs/architecture/hv-ctl.md).

use alloc::vec::Vec;
use vstd::prelude::*;

use super::e820::{Kind, Region};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
#[cfg(verus_only)]
use super::e820::spec::{has, sorted};

verus! {

/// The map `map` with the addresses of `r` given `r`'s kind, in `out`, which this clears first: the
/// parts of `map`'s regions before `r`, then `r`, then the parts after it. Regions of one kind may
/// touch, which `e820::build` merges. `r` splits one region of `map` in two at most, so `out` ends
/// with 2 regions more than `map` at most.
pub fn overlay(map: &[Region], r: Region, out: &mut Vec<Region>)
    requires
        sorted(map@),
        r.start < r.end,
    ensures
        sorted(final(out)@),
        final(out)@.len() <= map@.len() + 2,
        forall|a: int, k: Kind|
            #![trigger has(final(out)@, a, k)]
            #![trigger has(map@, a, k)]
            has(final(out)@, a, k) == if r.start <= a < r.end {
                k == r.kind
            } else {
                has(map@, a, k)
            },
{
    let mut q = 0;
    while q < map.len() && map[q].end <= r.end
        invariant
            q <= map.len(),
            forall|t: int| 0 <= t < q ==> #[trigger] map@[t].end <= r.end,
        decreases map.len() - q,
    {
        q += 1;
    }
    out.clear();
    let mut p = 0;
    while p < map.len() && map[p].start < r.start
        invariant
            p <= map.len(),
            q <= map.len(),
            forall|t: int| 0 <= t < q ==> #[trigger] map@[t].end <= r.end,
            q < map.len() ==> map@[q as int].end > r.end,
            out@.len() == p,
            forall|t: int| 0 <= t < p ==> #[trigger] map@[t].start < r.start,
            forall|t: int| 0 <= t < p ==> #[trigger] out@[t] == spec::before(map@[t], r),
        decreases map.len() - p,
    {
        let m = map[p];
        out.push(
            Region {
                start: m.start,
                end: if m.end < r.start {
                    m.end
                } else {
                    r.start
                },
                kind: m.kind,
            },
        );
        p += 1;
    }
    out.push(r);
    let mut j = q;
    while j < map.len()
        invariant
            p <= map.len(),
            q <= j <= map.len(),
            forall|t: int| 0 <= t < q ==> #[trigger] map@[t].end <= r.end,
            q < map.len() ==> map@[q as int].end > r.end,
            forall|t: int| 0 <= t < p ==> #[trigger] map@[t].start < r.start,
            p < map.len() ==> map@[p as int].start >= r.start,
            out@.len() == p + 1 + (j - q),
            out@[p as int] == r,
            forall|t: int| 0 <= t < p ==> #[trigger] out@[t] == spec::before(map@[t], r),
            forall|t: int| q <= t < j ==> #[trigger] out@[p + 1 + t - q] == spec::after(map@[t], r),
        decreases map.len() - j,
    {
        let m = map[j];
        out.push(
            Region {
                start: if m.start > r.end {
                    m.start
                } else {
                    r.end
                },
                end: m.end,
                kind: m.kind,
            },
        );
        j += 1;
    }
    proof {
        proofs::lemma_overlay(map@, r, out@, p as int, q as int);
        // Only the region at q can start before r and end after it.
        assert(p <= q + 1) by {
            if p > q + 1 {
                assert(map@[q + 1].start < r.start);
                assert(map@[q as int].end <= map@[q + 1].start);
            }
        }
    }
}

/// The map `map` without the addresses `start..end`, in `out`, which this clears first: the parts
/// of `map`'s regions before the hole, then the parts after it. A region that the hole splits gives
/// two pieces, and one that it covers whole gives none, so the hole is a gap in `out`, with no
/// kind. Only a region that the hole splits adds one, so `out` ends with 1 region more than `map`
/// at most.
pub fn omit(map: &[Region], start: u64, end: u64, out: &mut Vec<Region>)
    requires
        sorted(map@),
        start < end,
    ensures
        sorted(final(out)@),
        final(out)@.len() <= map@.len() + 1,
        forall|a: int, k: Kind|
            #![trigger has(final(out)@, a, k)]
            #![trigger has(map@, a, k)]
            has(final(out)@, a, k) == (!(start <= a < end) && has(map@, a, k)),
{
    // The hole as a region, for the pieces that `spec::before` and `spec::after` cut: no piece
    // reads its kind.
    let r = Region { start, end, kind: Kind::Reserved };
    let mut q = 0;
    while q < map.len() && map[q].end <= r.end
        invariant
            q <= map.len(),
            forall|t: int| 0 <= t < q ==> #[trigger] map@[t].end <= r.end,
        decreases map.len() - q,
    {
        q += 1;
    }
    out.clear();
    let mut p = 0;
    while p < map.len() && map[p].start < r.start
        invariant
            p <= map.len(),
            q <= map.len(),
            forall|t: int| 0 <= t < q ==> #[trigger] map@[t].end <= r.end,
            q < map.len() ==> map@[q as int].end > r.end,
            out@.len() == p,
            forall|t: int| 0 <= t < p ==> #[trigger] map@[t].start < r.start,
            forall|t: int| 0 <= t < p ==> #[trigger] out@[t] == spec::before(map@[t], r),
        decreases map.len() - p,
    {
        let m = map[p];
        out.push(
            Region {
                start: m.start,
                end: if m.end < r.start {
                    m.end
                } else {
                    r.start
                },
                kind: m.kind,
            },
        );
        p += 1;
    }
    let mut j = q;
    while j < map.len()
        invariant
            p <= map.len(),
            q <= j <= map.len(),
            forall|t: int| 0 <= t < q ==> #[trigger] map@[t].end <= r.end,
            q < map.len() ==> map@[q as int].end > r.end,
            forall|t: int| 0 <= t < p ==> #[trigger] map@[t].start < r.start,
            p < map.len() ==> map@[p as int].start >= r.start,
            out@.len() == p + (j - q),
            forall|t: int| 0 <= t < p ==> #[trigger] out@[t] == spec::before(map@[t], r),
            forall|t: int| q <= t < j ==> #[trigger] out@[p + t - q] == spec::after(map@[t], r),
        decreases map.len() - j,
    {
        let m = map[j];
        out.push(
            Region {
                start: if m.start > r.end {
                    m.start
                } else {
                    r.end
                },
                end: m.end,
                kind: m.kind,
            },
        );
        j += 1;
    }
    proof {
        proofs::lemma_omit(map@, r, out@, p as int, q as int);
        // Only the region at q can start before the hole and end after it.
        assert(p <= q + 1) by {
            if p > q + 1 {
                assert(map@[q + 1].start < r.start);
                assert(map@[q as int].end <= map@[q + 1].start);
            }
        }
    }
}

/// The map `map` with each region of `rs` overlaid on it in turn, as [`overlay`] does, in `out`:
/// where two regions of `rs` overlap, the later one's kind wins. `proofs::lemma_kept` gives what
/// that means for a kind that no region of `rs` has, such as RAM. The steps alternate between
/// `out` and `scratch`, which this clears, and each step's map has 2 regions more than the last at
/// most. So with room for `map.len() + 2 * rs.len()` regions in each, the steps allocate nothing,
/// which matters on a heap that never frees, such as hv's.
pub fn overlay_all(map: &[Region], rs: &[Region], out: &mut Vec<Region>, scratch: &mut Vec<Region>)
    requires
        sorted(map@),
        forall|i: int| 0 <= i < rs@.len() ==> #[trigger] rs@[i].start < rs@[i].end,
    ensures
        sorted(final(out)@),
        final(out)@.len() <= map@.len() + 2 * rs@.len(),
        forall|a: int, k: Kind|
            #![trigger has(final(out)@, a, k)]
            has(final(out)@, a, k) == spec::overlaid(map@, rs@, a, k),
{
    out.clear();
    let mut j = 0;
    while j < map.len()
        invariant
            j <= map.len(),
            out@ =~= map@.subrange(0, j as int),
        decreases map.len() - j,
    {
        out.push(map[j]);
        j += 1;
    }
    assert(out@ =~= map@);
    assert(rs@.subrange(0, 0).len() == 0);
    let mut i = 0;
    while i < rs.len()
        invariant
            i <= rs.len(),
            forall|t: int| 0 <= t < rs@.len() ==> #[trigger] rs@[t].start < rs@[t].end,
            sorted(out@),
            out@.len() <= map@.len() + 2 * i,
            forall|a: int, k: Kind|
                #![trigger has(out@, a, k)]
                has(out@, a, k) == spec::overlaid(map@, rs@.subrange(0, i as int), a, k),
        decreases rs.len() - i,
    {
        overlay(out.as_slice(), rs[i], scratch);
        proof {
            proofs::lemma_overlaid_step(map@, rs@, i as int);
        }
        core::mem::swap(out, scratch);
        i += 1;
    }
    assert(rs@.subrange(0, rs@.len() as int) =~= rs@);
}

} // verus!
