// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why the region list holds every descriptor once, in order.

use vstd::prelude::*;

use super::Region;
use super::spec::{covered, described, ordered, region, separate, sorted, tiles};
use crate::map::spec::{count, descriptor, valid};

verus! {

/// A valid map's descriptors tile.
pub proof fn lemma_valid_tiles(map: Seq<u8>, size: nat, version: u32, limit: nat)
    requires
        valid(map, size, version, limit),
    ensures
        tiles(map, size),
{
    reveal(separate);
    assert forall|i: int| 0 <= i < count(map, size) implies #[trigger] descriptor(
        map,
        size,
        i,
    ).pages > 0 by {
        assert(descriptor(map, size, i).fits(limit));
    }
}

/// Two descriptors of a tiling map that start at the same frame are the same descriptor.
pub proof fn lemma_same_first(map: Seq<u8>, size: nat, i: int, j: int)
    requires
        tiles(map, size),
        0 <= i < count(map, size),
        0 <= j < count(map, size),
        descriptor(map, size, i).first() == descriptor(map, size, j).first(),
    ensures
        i == j,
{
    reveal(separate);
    assert(descriptor(map, size, i).pages > 0);
    if i < j {
        assert(descriptor(map, size, i).disjoint(descriptor(map, size, j)));
    } else if j < i {
        assert(descriptor(map, size, j).disjoint(descriptor(map, size, i)));
    }
}

/// Once the sort writes the region of descriptor `best`, the one with the least first frame at
/// or above `next`, it has written every descriptor that starts at or below that frame.
pub proof fn lemma_written(map: Seq<u8>, size: nat, source: Seq<int>, next: int, best: int)
    requires
        tiles(map, size),
        0 <= best < count(map, size),
        next <= descriptor(map, size, best).first(),
        forall|j: int|
            0 <= j < count(map, size) && next <= #[trigger] descriptor(map, size, j).first()
                ==> descriptor(map, size, best).first() <= descriptor(map, size, j).first(),
        forall|i: int|
            0 <= i < count(map, size) && #[trigger] descriptor(map, size, i).first() < next
                ==> source.contains(i),
    ensures
        forall|i: int|
            0 <= i < count(map, size) && #[trigger] descriptor(map, size, i).first() < descriptor(
                map,
                size,
                best,
            ).first() + 1 ==> source.push(best).contains(i),
{
    let pushed = source.push(best);
    assert forall|i: int|
        0 <= i < count(map, size) && #[trigger] descriptor(map, size, i).first() < descriptor(
            map,
            size,
            best,
        ).first() + 1 implies pushed.contains(i) by {
        if descriptor(map, size, i).first() < next {
            assert(source.contains(i));
            let a = choose|a: int| 0 <= a < source.len() && source[a] == i;
            assert(pushed[a] == i);
        } else {
            lemma_same_first(map, size, i, best);
            assert(pushed[source.len() as int] == i);
        }
    }
}

/// The regions that the sort wrote once no descriptor is left are the sorted list.
pub proof fn lemma_sorted(map: Seq<u8>, size: nat, out: Seq<Region>, source: Seq<int>, k: int)
    requires
        tiles(map, size),
        0 <= k <= out.len(),
        source.len() == k,
        forall|a: int|
            #![trigger out[a]]
            0 <= a < k ==> {
                &&& 0 <= source[a] < count(map, size)
                &&& out[a] == region(descriptor(map, size, source[a]))
            },
        forall|a: int, b: int|
            #![trigger out[a], out[b]]
            0 <= a < b < k ==> out[a].start < out[b].start,
        forall|i: int| 0 <= i < count(map, size) ==> #[trigger] source.contains(i),
    ensures
        sorted(map, size, out, k),
{
    reveal(sorted);
    lemma_described(map, size, out, source, k);
    lemma_covered(map, size, out, source, k);
    lemma_ordered(map, size, out, source, k);
}

/// Each region that the sort wrote is a descriptor's.
proof fn lemma_described(map: Seq<u8>, size: nat, out: Seq<Region>, source: Seq<int>, k: int)
    requires
        source.len() == k,
        forall|a: int|
            #![trigger out[a]]
            0 <= a < k ==> {
                &&& 0 <= source[a] < count(map, size)
                &&& out[a] == region(descriptor(map, size, source[a]))
            },
    ensures
        described(map, size, out, k),
{
    reveal(described);
    assert forall|a: int| #![trigger out[a]] 0 <= a < k implies exists|i: int|
        #![trigger descriptor(map, size, i)]
        0 <= i < count(map, size) && out[a] == region(descriptor(map, size, i)) by {
        assert(out[a] == region(descriptor(map, size, source[a])));
    }
}

/// Every descriptor's region is among those that the sort wrote.
proof fn lemma_covered(map: Seq<u8>, size: nat, out: Seq<Region>, source: Seq<int>, k: int)
    requires
        source.len() == k,
        forall|a: int|
            #![trigger out[a]]
            0 <= a < k ==> {
                &&& 0 <= source[a] < count(map, size)
                &&& out[a] == region(descriptor(map, size, source[a]))
            },
        forall|i: int| 0 <= i < count(map, size) ==> #[trigger] source.contains(i),
    ensures
        covered(map, size, out, k),
{
    reveal(covered);
    assert forall|i: int|
        #![trigger descriptor(map, size, i)]
        0 <= i < count(map, size) implies exists|a: int|
        #![trigger out[a]]
        0 <= a < k && out[a] == region(descriptor(map, size, i)) by {
        assert(source.contains(i));
        let a = choose|a: int| 0 <= a < source.len() && source[a] == i;
        assert(out[a] == region(descriptor(map, size, i)));
    }
}

/// The regions that the sort wrote don't overlap, in order: each ends before the next one starts.
proof fn lemma_ordered(map: Seq<u8>, size: nat, out: Seq<Region>, source: Seq<int>, k: int)
    requires
        tiles(map, size),
        source.len() == k,
        forall|a: int|
            #![trigger out[a]]
            0 <= a < k ==> {
                &&& 0 <= source[a] < count(map, size)
                &&& out[a] == region(descriptor(map, size, source[a]))
            },
        forall|a: int, b: int|
            #![trigger out[a], out[b]]
            0 <= a < b < k ==> out[a].start < out[b].start,
    ensures
        ordered(out, k),
{
    reveal(separate);
    assert forall|a: int, b: int| 0 <= a < b < k implies #[trigger] out[a].end()
        <= #[trigger] out[b].start by {
        let (p, q) = (source[a], source[b]);
        assert(out[a].start < out[b].start);
        assert(out[a] == region(descriptor(map, size, p)));
        assert(out[b] == region(descriptor(map, size, q)));
        if p < q {
            assert(descriptor(map, size, p).disjoint(descriptor(map, size, q)));
        } else if q < p {
            assert(descriptor(map, size, q).disjoint(descriptor(map, size, p)));
        }
    }
}

} // verus!
