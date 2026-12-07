// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What each stage of the exit pipeline (`Block::route`) promises of the block that it leaves.

use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;
use hv_virt::guest::spec::{Guest, ran};
use vstd::prelude::*;

use super::Route;
use crate::block::Block;

verus! {

/// Block `new` keeps what every stage of the exit pipeline keeps of block `old`: the placement, the
/// canonical form, and the filter.
pub open spec fn kept(old: Block, new: Block) -> bool {
    &&& new.placement() == old.placement()
    &&& old.canonical() ==> new.canonical()
    &&& forall|c: Caps| #[trigger] new.filter_ok(c) == old.filter_ok(c)
}

/// What route `r` leaves of block `new` after an exit whose run left the view `g`: every route but
/// `PutBack` leaves the view as a run from `g` could (hv-virt's `ran`), but for the plan's next
/// injection, and an exit that it reports is well formed, one that `g` allows, and leaves no
/// injection planned, as is the case for a step's entry.
pub open spec fn routed(g: Guest, new: Block, r: Route) -> bool {
    &&& !(r is PutBack) ==> ran(g, Guest { injection: None, ..new.guest() })
    &&& r matches Route::Report(info) ==> {
        &&& info.wf()
        &&& g.allows_exit(info.exit)
        &&& new.guest().injection is None
    }
    &&& r is Step ==> new.guest().injection is None
}

} // verus!
