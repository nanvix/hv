// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bringing VT-d up at boot (docs/architecture/boot.md, "VT-d first"). hv builds the identity
//! domain over every frame below a bound except the frames that it keeps.

use crate::domain::Domain;
use hv_paging::mem::{FrameAlloc, TableMem};
use vstd::prelude::*;

#[cfg(test)]
mod tests;

verus! {

/// The frames from frame `start` up to frame `end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frames {
    pub start: u64,
    pub end: u64,
}

/// Why hv couldn't bring VT-d up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The bound lies beyond what the domain can map, or the frames that hv keeps aren't sorted,
    /// disjoint, nonempty ranges below it.
    Ranges,
    /// The allocators ran out of frames for tables.
    OutOfMemory,
}

/// Whether frame `f` lies in one of the ranges `keep`.
pub open spec fn kept(keep: Seq<Frames>, f: nat) -> bool {
    exists|j: int| #![trigger keep[j]] 0 <= j < keep.len() && keep[j].start <= f < keep[j].end
}

/// Whether the ranges `keep` are nonempty, sorted, disjoint, and below frame `bound`.
pub open spec fn sorted(keep: Seq<Frames>, bound: u64) -> bool {
    &&& forall|j: int|
        #![trigger keep[j]]
        0 <= j < keep.len() ==> keep[j].start < keep[j].end <= bound
    &&& forall|j: int, k: int|
        #![trigger keep[j], keep[k]]
        0 <= j < k < keep.len() ==> keep[j].end <= keep[k].start
}

/// Maps, in the empty `domain`, every frame below `bound` that no range of `keep` holds, each
/// to itself. If it fails, the domain is unusable.
pub fn map_identity<M: TableMem, A: FrameAlloc>(
    domain: &mut Domain<M, A>,
    keep: &[Frames],
    bound: u64,
) -> (r: Result<(), Error>)
    requires
        old(domain).wf(),
        old(domain).hidden() == Set::<nat>::empty(),
        old(domain).mapped() == Set::<nat>::empty(),
    ensures
        final(domain).spec_root() == old(domain).spec_root(),
        final(domain).spec_max_leaf() == old(domain).spec_max_leaf(),
        final(domain).spec_max_phys() == old(domain).spec_max_phys(),
        final(domain).hidden() == Set::<nat>::empty(),
        r is Ok ==> {
            &&& final(domain).wf()
            &&& forall|f: nat| #[trigger]
                final(domain).mapped().contains(f) <==> f < bound && !kept(keep@, f)
        },
{
    if bound > 0x10_0000_0000 || bound * 0x1000 > domain.max_phys() || !check_ranges(keep, bound) {
        return Err(Error::Ranges);
    }
    let mut next: u64 = 0;
    let mut i: usize = 0;
    while i < keep.len()
        invariant
            domain.wf(),
            domain.hidden() == Set::<nat>::empty(),
            domain.spec_root() == old(domain).spec_root(),
            domain.spec_max_leaf() == old(domain).spec_max_leaf(),
            domain.spec_max_phys() == old(domain).spec_max_phys(),
            sorted(keep@, bound),
            bound * 0x1000 <= domain.spec_max_phys(),
            i <= keep.len(),
            next <= bound,
            i < keep.len() ==> next <= keep@[i as int].start,
            forall|j: int| #![trigger keep@[j]] 0 <= j < i ==> keep@[j].end <= next,
            forall|f: nat| #[trigger] domain.mapped().contains(f) <==> f < next && !kept(keep@, f),
        decreases keep.len() - i,
    {
        let r = keep[i];
        if r.start > next {
            let mapped = domain.map(next, r.start - next);
            if mapped.is_err() {
                return Err(Error::OutOfMemory);
            }
        }
        proof {
            assert forall|f: nat| #[trigger]
                domain.mapped().contains(f) <==> f < r.end && !kept(keep@, f) by {
                if next <= f < r.start {
                    lemma_gap(keep@, bound, i as int, next as nat, f);
                }
                if r.start <= f < r.end {
                    assert(keep@[i as int].start <= f < keep@[i as int].end);
                }
            }
            if i + 1 < keep.len() {
                assert(keep@[i as int].end <= keep@[i + 1].start);
            }
        }
        next = r.end;
        i += 1;
    }
    if bound > next {
        if domain.map(next, bound - next).is_err() {
            return Err(Error::OutOfMemory);
        }
        proof {
            assert forall|f: nat| #[trigger]
                domain.mapped().contains(f) <==> f < bound && !kept(keep@, f) by {
                if next <= f {
                    lemma_gap(keep@, bound, keep@.len() as int, next as nat, f);
                }
            }
        }
    }
    Ok(())
}

/// Checks that the ranges `keep` are nonempty, sorted, disjoint, and below frame `bound`.
fn check_ranges(keep: &[Frames], bound: u64) -> (ok: bool)
    ensures
        ok == sorted(keep@, bound),
{
    let mut i: usize = 0;
    while i < keep.len()
        invariant
            i <= keep.len(),
            forall|j: int|
                #![trigger keep@[j]]
                0 <= j < i ==> keep@[j].start < keep@[j].end <= bound,
            forall|j: int, k: int|
                #![trigger keep@[j], keep@[k]]
                0 <= j < k < i ==> keep@[j].end <= keep@[k].start,
        decreases keep.len() - i,
    {
        let r = keep[i];
        if r.start >= r.end || r.end > bound {
            return false;
        }
        if i > 0 && keep[i - 1].end > r.start {
            return false;
        }
        proof {
            assert forall|j: int, k: int|
                #![trigger keep@[j], keep@[k]]
                0 <= j < k < i + 1 implies keep@[j].end <= keep@[k].start by {
                if k == i && j + 1 < i {
                    assert(keep@[j].end <= keep@[i - 1].start);
                    assert(keep@[i - 1].start < keep@[i - 1].end);
                }
            }
        }
        i += 1;
    }
    true
}

/// Frame `f`, from `next` on and below where range `i` starts, lies in no range of `keep`, when
/// every range before range `i` ends by `next`.
proof fn lemma_gap(keep: Seq<Frames>, bound: u64, i: int, next: nat, f: nat)
    requires
        sorted(keep, bound),
        0 <= i <= keep.len(),
        forall|j: int| #![trigger keep[j]] 0 <= j < i ==> keep[j].end <= next,
        next <= f,
        i < keep.len() ==> f < keep[i].start,
    ensures
        !kept(keep, f),
{
    if kept(keep, f) {
        let j = choose|j: int|
            #![trigger keep[j]]
            0 <= j < keep.len() && keep[j].start <= f < keep[j].end;
        if j > i {
            assert(keep[i].end <= keep[j].start);
        }
    }
}

} // verus!
