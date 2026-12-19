// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The view of the identity domain: the frames that it maps, each to itself.

use hv_paging::table::Leaf;
use hv_paging::table::spec::{low, translates};
use vstd::prelude::*;

use super::*;

verus! {

/// The frames below 2^48, which 4-level tables can map.
pub spec const FRAMES: nat = 0x10_0000_0000;

/// The address of frame `f`.
pub open spec fn frame_addr(f: nat) -> u64 {
    (f * 0x1000) as u64
}

/// The rights of every page of the domain: DMA may read and write.
pub open spec fn rw() -> Rights {
    Rights { read: true, write: true }
}

/// `leaf`, the page that maps `v`, if any, translates `v` to itself, readably and writably.
pub open spec fn identity(leaf: Option<Leaf<Rights>>, v: u64) -> bool {
    leaf is Some ==> translates(leaf, v, low(v) as int, rw())
}

/// The `pages` frames from frame `start` on.
pub open spec fn frames(start: nat, pages: nat) -> Set<nat> {
    Set::<nat>::range(start, start + pages)
}

impl<F: IdentityFormat, M: TableMem, A: FrameAlloc> Domain<F, M, A> {
    /// `d` is a well-formed domain with this domain's root, largest pages, and bound, whose
    /// allocator handed out the same frames for other uses.
    pub open spec fn like(&self, d: &Self) -> bool {
        &&& d.wf()
        &&& d.spec_root() == self.spec_root()
        &&& d.spec_max_leaf() == self.spec_max_leaf()
        &&& d.spec_max_phys() == self.spec_max_phys()
        &&& d.others() == self.others()
    }

    /// What the memory of the tables held before change `k` of `new`'s history, which follows
    /// this domain's: this domain's tables before the first one.
    pub open spec fn before(&self, new: &Self, k: int) -> Map<u64, Seq<u64>>
        recommends
            self.history().len() <= k < new.history().len(),
    {
        if k == self.history().len() {
            self.contents()
        } else {
            new.history()[k - 1]
        }
    }

    /// How many changes `new`'s history adds to this domain's.
    pub open spec fn writes(&self, new: &Self) -> nat {
        (new.history().len() - self.history().len()) as nat
    }

    /// What the memory of the tables held after the first `j` changes that `new`'s history adds
    /// to this domain's: this domain's tables before the first one.
    pub open spec fn after(&self, new: &Self, j: nat) -> Map<u64, Seq<u64>> {
        if j == 0 {
            self.contents()
        } else {
            new.history()[self.history().len() + j - 1]
        }
    }

    /// Change `k` of `new`'s history took memory that holds the tables of `d` to memory that
    /// holds those of `e`, which keeps `d`'s tables. Both are domains like this one, and `e`
    /// maps only frames that this domain or `new` maps.
    pub open spec fn write_by(&self, new: &Self, k: int, d: Self, e: Self) -> bool {
        &&& self.like(&d)
        &&& self.like(&e)
        &&& d.kept_by(&e)
        &&& e.mapped() <= self.mapped() + new.mapped()
        &&& d.contents().submap_of(self.before(new, k))
        &&& e.contents().submap_of(new.history()[k])
    }

    /// Some domains `d` and `e` account for change `k` of `new`'s history, as `write_by` says.
    pub open spec fn written_at(&self, new: &Self, k: int) -> bool {
        exists|d: Self, e: Self| #[trigger] self.write_by(new, k, d, e)
    }

    /// `new`'s tables came from this domain's one write at a time: `new`'s history extends this
    /// domain's, and `written_at` accounts for each change in between. A unit that walks the
    /// tables at any point then finds only frames that this domain or `new` maps, and it keeps
    /// reaching the paging-structure entries that it reached before the last write.
    pub open spec fn written(&self, new: &Self) -> bool {
        &&& self.history().len() <= new.history().len()
        &&& new.history().subrange(0, self.history().len() as int) == self.history()
        &&& forall|k: int|
            self.history().len() <= k < new.history().len() ==> #[trigger] self.written_at(new, k)
    }
}

} // verus!
