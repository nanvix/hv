// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP tags of children's VPs (VMX: their VPIDs; docs/architecture/
//! partitions-and-world-switch.md, "VMCS migration").
//!
//! Where hv's processors give each child VP a tag of its own (VMX), VP `i` of partition `p` takes
//! `own_vp_tag(p, i)`, which no other VP of its partition takes, and which none of partitions 1 to
//! 255 shares with another. Elsewhere (SVM, whose processors map tags to ASIDs on each CPU), every
//! child VP takes the children's shared tag (`dispatch::CHILD_VP_TAG`). Each VP slot of the
//! directory has its VP's tag for good (`spec_child_vp_tag`, `directory::slot::Slot::tag`), which
//! CreateVp gives a new VP (`vps::regs::build`), and the slots' run-owner protocol parks and hands
//! out a VP's record only under it (`directory::Records::parked`): so a VP keeps one tag for its
//! life, and no two VPs of a partition take the same tag of their own
//! (`proofs::lemma_child_apart`). Within one iteration of DispatchVp's run loop, which keeps the
//! tag from one iteration to the next, that the entry runs under it rests on hv-virt's specs of
//! the block's setters between, which no assertion checks (docs/theorem-coverage.md, T4). VPs of
//! two partitions that share a tag stay apart all the same: a CPU caches a VP's guest-linear
//! translations under its tag and its partition's nested root, and uses them only under both.
//! When a tag passes to another VP, each CPU drops its old translations under the tag and the
//! nested root before the new VP uses them there: a VP created again in its slot, whose new record
//! no CPU's translations are current for, flushes the tag on each CPU at its first dispatch there
//! (`dispatch`), and another partition's VPs use theirs only under their own partition's nested
//! root, which hv reuses only after the retire protocol purged it from every CPU (T4,
//! hv-shootdown).

use vstd::prelude::*;

use crate::directory::MAX_VPS;
use crate::dispatch::CHILD_VP_TAG;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(test)]
mod tests;

verus! {

/// The first VP tag that a child's VP takes for its own: after the root's VPs' (1) and the
/// children's shared one (`CHILD_VP_TAG`). VMX's VPID 0 is VMX root operation's.
pub const FIRST_OWN_VP_TAG: u64 = 3;

/// The last VP tag, the last of VMX's 16-bit VPIDs.
pub const LAST_VP_TAG: u64 = 0xffff;

/// How many partition identifiers have own tags apart from each other's: identifier `p` takes the
/// `MAX_VPS` tags of `p` modulo this, which fit below `LAST_VP_TAG`.
pub const TAGGED_PARTITIONS: u64 = 255;

/// The VP tag of its own of VP `i` of partition `p`.
pub open spec fn spec_own_vp_tag(p: nat, i: nat) -> nat {
    FIRST_OWN_VP_TAG as nat + p % TAGGED_PARTITIONS as nat * MAX_VPS as nat + i
}

/// The VP tag of its own of VP `i` of partition `p` (`spec_own_vp_tag`): neither the root's nor the
/// children's shared one, and within VMX's VPIDs.
pub fn own_vp_tag(p: u16, i: u32) -> (t: u64)
    requires
        i < MAX_VPS,
    ensures
        t == spec_own_vp_tag(p as nat, i as nat),
        FIRST_OWN_VP_TAG <= t <= LAST_VP_TAG,
{
    proof {
        proofs::lemma_own_range(p as nat, i as nat);
    }
    FIRST_OWN_VP_TAG + p as u64 % TAGGED_PARTITIONS * MAX_VPS + i as u64
}

/// The VP tag that CreateVp gives VP `i` of partition `p`: its own where hv's processors give each
/// child VP one (`own`), and the children's shared one otherwise.
pub open spec fn spec_child_vp_tag(own: bool, p: nat, i: nat) -> nat {
    if own {
        spec_own_vp_tag(p, i)
    } else {
        CHILD_VP_TAG as nat
    }
}

/// The VP tag that CreateVp gives VP `i` of partition `p` (`spec_child_vp_tag`).
pub fn child_vp_tag(own: bool, p: u16, i: u32) -> (t: u64)
    requires
        i < MAX_VPS,
    ensures
        t == spec_child_vp_tag(own, p as nat, i as nat),
        CHILD_VP_TAG <= t <= LAST_VP_TAG,
{
    if own {
        own_vp_tag(p, i)
    } else {
        CHILD_VP_TAG
    }
}

} // verus!
