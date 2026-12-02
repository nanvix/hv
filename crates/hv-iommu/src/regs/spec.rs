// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How a unit's state may change between hv's accesses.

use vstd::prelude::*;

use super::*;

verus! {

/// No command is in progress.
pub open spec fn idle(hw: Hw) -> bool {
    !hw.srtp && hw.te == hw.tes
}

/// The changes that the unit makes on its own: a command in progress may complete. A completed
/// "set root table pointer" latches RTADDR_REG and sets RTPS, and TES follows TE (§11.4.4,
/// §11.4.5).
pub open spec fn progress(pre: Hw, post: Hw) -> bool {
    &&& post.ver == pre.ver && post.cap == pre.cap && post.ecap == pre.ecap
    &&& post.rtaddr == pre.rtaddr && post.te == pre.te
    &&& post.tes == pre.tes || post.tes == pre.te
    &&& (post.srtp == pre.srtp && post.rtps == pre.rtps && post.rta == pre.rta) || (pre.srtp
        && !post.srtp && post.rtps && post.rta == pre.rtaddr)
}

} // verus!
