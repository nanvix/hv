// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Giving a range of a memory map one kind, as hv does when it reserves what the root mustn't use
//! as RAM in the map it builds from the memory's owners: the RMRRs, the pages of the root's ACPI
//! view, and hv's EFI tables.

use alloc::vec::Vec;
use vstd::prelude::*;

use super::e820::Region;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
#[cfg(verus_only)]
use super::e820::{
    Kind,
    spec::{has, sorted},
};

verus! {

/// The map `map` with the addresses of `r` given `r`'s kind: the parts of `map`'s regions before
/// `r`, then `r`, then the parts after it. Regions of one kind may touch, which `e820::build`
/// merges.
pub fn overlay(map: &[Region], r: Region) -> (out: Vec<Region>)
    requires
        sorted(map@),
        r.start < r.end,
    ensures
        sorted(out@),
        forall|a: int, k: Kind|
            #![trigger has(out@, a, k)]
            #![trigger has(map@, a, k)]
            has(out@, a, k) == if r.start <= a < r.end {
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
    let mut out: Vec<Region> = Vec::new();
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
    }
    out
}

/// The map `map` with each region of `rs` overlaid on it in turn, as [`overlay`] does: where two
/// regions of `rs` overlap, the later one's kind wins. `proofs::lemma_kept` gives what that
/// means for a kind that no region of `rs` has, such as RAM.
pub fn overlay_all(map: &[Region], rs: &[Region]) -> (out: Vec<Region>)
    requires
        sorted(map@),
        forall|i: int| 0 <= i < rs@.len() ==> #[trigger] rs@[i].start < rs@[i].end,
    ensures
        sorted(out@),
        forall|a: int, k: Kind|
            #![trigger has(out@, a, k)]
            has(out@, a, k) == spec::overlaid(map@, rs@, a, k),
{
    let mut out = vstd::slice::slice_to_vec(map);
    assert(rs@.subrange(0, 0).len() == 0);
    let mut i = 0;
    while i < rs.len()
        invariant
            i <= rs.len(),
            forall|t: int| 0 <= t < rs@.len() ==> #[trigger] rs@[t].start < rs@[t].end,
            sorted(out@),
            forall|a: int, k: Kind|
                #![trigger has(out@, a, k)]
                has(out@, a, k) == spec::overlaid(map@, rs@.subrange(0, i as int), a, k),
        decreases rs.len() - i,
    {
        let next = overlay(out.as_slice(), rs[i]);
        proof {
            proofs::lemma_overlaid_step(map@, rs@, i as int);
        }
        out = next;
        i += 1;
    }
    assert(rs@.subrange(0, rs@.len() as int) =~= rs@);
    out
}

} // verus!
