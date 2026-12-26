// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How a unit's state may change between hv's accesses, and the invalidation queue as the unit
//! reads it.

use crate::descriptor::spec::{Desc, decode};
use vstd::prelude::*;

use super::*;

verus! {

/// No command of GCMD_REG is in progress.
pub open spec fn gcmd_idle(hw: Hw) -> bool {
    !hw.srtp && hw.te == hw.tes && hw.qie == hw.qies && hw.ire == hw.ires
}

/// No command is in progress. A write of PMEN_REG's EPM is one too, until PRS has followed it
/// (§6.9, §11.4.8.1).
pub open spec fn idle(hw: Hw) -> bool {
    gcmd_idle(hw) && hw.epm == hw.prs
}

/// The changes that the unit makes on its own: a command in progress may complete, and so may
/// submitted descriptors, in order. A completed "set root table pointer" latches RTADDR_REG and
/// sets RTPS, TES, QIES, and IRES follow TE, QIE, and IRE, and PMEN_REG.PRS follows EPM (§6.5.2,
/// §11.4.4, §11.4.5, §11.4.8.1).
pub open spec fn progress(pre: Hw, post: Hw) -> bool {
    &&& post.ver == pre.ver && post.cap == pre.cap && post.ecap == pre.ecap && post.haw == pre.haw
    &&& post.rtaddr == pre.rtaddr && post.te == pre.te && post.qie == pre.qie
    &&& post.ire == pre.ire
    &&& post.tes == pre.tes || post.tes == pre.te
    &&& post.qies == pre.qies || post.qies == pre.qie
    &&& post.ires == pre.ires || post.ires == pre.ire
    &&& post.epm == pre.epm && (post.prs == pre.prs || post.prs == pre.epm)
    &&& (post.srtp == pre.srtp && post.rtps == pre.rtps && post.rta == pre.rta) || (pre.srtp
        && !post.srtp && post.rtps && post.rta == pre.rtaddr)
    &&& post.iqa == pre.iqa && post.tail == pre.tail && post.submitted == pre.submitted
    &&& pre.completed <= post.completed <= post.submitted.len()
}

/// `queue` holds the queue's frame at `frame`.
pub open spec fn holds_queue<M: TableMem>(queue: &M, frame: u64) -> bool {
    &&& queue.inv()
    &&& queue.contents().contains_key(frame)
    &&& queue.contents()[frame].len() == 2 * SLOTS
}

/// The number of slots from slot `from` up to slot `to`, around the queue.
pub open spec fn slots(from: u64, to: u64) -> nat {
    if from <= to {
        (to - from) as nat
    } else {
        (to + SLOTS - from) as nat
    }
}

/// The descriptor in slot `slot` of the queue's frame, `frame`.
pub open spec fn slot(frame: Seq<u64>, slot: u64) -> Descriptor {
    Descriptor { lo: frame[2 * slot as int], hi: frame[2 * slot as int + 1] }
}

/// The descriptors in the slots from `from` up to `to` of the queue's frame, `frame`.
pub open spec fn queued(frame: Seq<u64>, from: u64, to: u64) -> Seq<Descriptor> {
    Seq::new(slots(from, to), |i: int| slot(frame, ((from + i) % SLOTS as int) as u64))
}

/// The descriptors up to slot `tail` fit in the queue beside those that the unit hasn't
/// completed, so that the unit doesn't overtake them.
pub open spec fn fits(hw: Hw, tail: u64) -> bool {
    slots(hw.tail, tail) + (hw.submitted.len() - hw.completed) < SLOTS
}

/// Every wait among `descs` writes its status word below 2^HAW, where the unit can reach it.
pub open spec fn waits_below(hw: Hw, descs: Seq<Descriptor>) -> bool {
    forall|i: int|
        #![trigger decode(descs[i])]
        0 <= i < descs.len() ==> match decode(descs[i]) {
            Some(Desc::Wait { addr, .. }) => addr >> hw.haw == 0,
            _ => true,
        }
}

/// The unit's version and capability registers, which never change, and the platform's host
/// address width are as they were.
pub open spec fn same_unit(pre: Hw, post: Hw) -> bool {
    post.ver == pre.ver && post.cap == pre.cap && post.ecap == pre.ecap && post.haw == pre.haw
}

/// The queue and interrupt remapping are as they were, but for descriptors that completed.
pub open spec fn kept(pre: Hw, post: Hw) -> bool {
    &&& same_unit(pre, post)
    &&& post.qie == pre.qie && post.ire == pre.ire
    &&& post.iqa == pre.iqa && post.tail == pre.tail && post.submitted == pre.submitted
    &&& post.completed == pre.completed || pre.completed <= post.completed <= post.submitted.len()
}

/// A completed wait descriptor wrote `data` to the status word at `addr`.
pub open spec fn waited(hw: Hw, addr: u64, data: u32) -> bool {
    exists|k: int|
        0 <= k < hw.completed && #[trigger] decode(hw.submitted[k]) == Some(
            Desc::Wait { addr, data },
        )
}

} // verus!
