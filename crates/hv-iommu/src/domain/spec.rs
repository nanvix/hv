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

} // verus!
