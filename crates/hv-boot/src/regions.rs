// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The regions that hv's frame table starts from: the memory map's descriptors, sorted by address,
//! each with the kind of memory that it holds. The firmware needn't sort its map, but the frame
//! table takes its regions in order.

use vstd::prelude::*;

use hv_abi_verus::boot::PAGE_SIZE;

#[cfg(verus_only)]
use crate::map::spec::{count, descriptor};
use crate::map::{self, Kind};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The frames `start..start + pages`, all of one kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Region {
    pub start: u64,
    pub pages: u64,
    pub kind: Kind,
}

/// Writes the regions of the `n` descriptors of `map`, sorted by address, to the start of `out`,
/// and returns how many it wrote, or `None` if `out` is too short for them all, in which case
/// `out` may hold some of them. A valid map's descriptors tile (`proofs::lemma_valid_tiles`).
pub fn sort(map: &[u8], descriptor_size: u32, n: usize, out: &mut [Region]) -> (result: Option<
    usize,
>)
    requires
        spec::tiles(map@, descriptor_size as nat),
        n == count(map@, descriptor_size as nat),
    ensures
        final(out).len() == old(out).len(),
        result matches Some(k) ==> k <= final(out).len() && spec::sorted(
            map@,
            descriptor_size as nat,
            final(out)@,
            k as int,
        ),
{
    let ghost size = descriptor_size as nat;
    // Which descriptor each region written so far is.
    let ghost mut source: Seq<int> = Seq::empty();
    let mut k: usize = 0;
    // The least first frame that the next region may have.
    let mut next: u64 = 0;
    loop
        invariant
            spec::tiles(map@, size),
            size == descriptor_size as nat,
            n == count(map@, size),
            out.len() == old(out).len(),
            k <= out.len(),
            source.len() == k,
            forall|a: int|
                #![trigger out@[a]]
                0 <= a < k ==> {
                    &&& 0 <= source[a] < n
                    &&& out@[a] == spec::region(descriptor(map@, size, source[a]))
                    &&& descriptor(map@, size, source[a]).first() < next
                },
            forall|a: int, b: int|
                #![trigger out@[a], out@[b]]
                0 <= a < b < k ==> out@[a].start < out@[b].start,
            forall|i: int|
                0 <= i < n && #[trigger] descriptor(map@, size, i).first() < next
                    ==> source.contains(i),
        decreases u64::MAX - next,
    {
        // The descriptor with the least first frame at or above `next`; `n` if there's none.
        let mut best = n;
        let mut best_first: u64 = 0;
        let mut i: usize = 0;
        while i < n
            invariant
                spec::tiles(map@, size),
                size == descriptor_size as nat,
                n == count(map@, size),
                i <= n,
                best == n ==> forall|j: int|
                    0 <= j < i ==> #[trigger] descriptor(map@, size, j).first() < next,
                best < n ==> {
                    &&& best < i
                    &&& best_first == descriptor(map@, size, best as int).first()
                    &&& next <= best_first
                    &&& forall|j: int|
                        0 <= j < i && next <= #[trigger] descriptor(map@, size, j).first()
                            ==> best_first <= descriptor(map@, size, j).first()
                },
                best <= n,
            decreases n - i,
        {
            let d = map::descriptor(map, descriptor_size, i);
            let first = d.physical_start / PAGE_SIZE;
            if first >= next && (best == n || first < best_first) {
                best = i;
                best_first = first;
            }
            i += 1;
        }
        if best == n {
            proof {
                assert forall|i: int| 0 <= i < n implies #[trigger] source.contains(i) by {
                    assert(descriptor(map@, size, i).first() < next);
                }
                proofs::lemma_sorted(map@, size, out@, source, k as int);
            }
            return Some(k);
        }
        if k == out.len() {
            return None;
        }
        let d = map::descriptor(map, descriptor_size, best);
        out[k] = Region {
            start: best_first,
            pages: d.pages,
            kind: map::kind(d.memory_type, d.attribute),
        };
        proof {
            proofs::lemma_written(map@, size, source, next as int, best as int);
            source = source.push(best as int);
        }
        k += 1;
        next = best_first + 1;
    }
}

} // verus!
