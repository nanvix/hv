// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How an AMD IOMMU's command buffer changes between hv's accesses, and the command buffer as the
//! IOMMU reads it (§2.4).

use hv_paging::mem::TableMem;
use vstd::prelude::*;

use super::*;
use crate::amdvi::command::Command;
use crate::amdvi::command::spec::{Cmd, decode};
use crate::amdvi::regs::spec::{control_on, log_base_of, log_len};
use crate::amdvi::regs::{CMD_BUF_EN, CONTROL_OFF, CONTROL_ON, IOMMU_EN};

verus! {

/// The IOMMU fetches the commands that hv hands it: IommuEn and CmdBufEn are set (MMIO 0018h), and
/// hv wrote the command buffer's base, for `SLOTS` entries.
pub open spec fn running(hw: Hw) -> bool {
    &&& hw.control & IOMMU_EN != 0
    &&& hw.control & CMD_BUF_EN != 0
    &&& hw.cmd_buf matches Some(r) && log_len(r) == SLOTS_LOG
}

/// The command buffer's frame, the base that hv wrote (MMIO 0008h).
pub open spec fn ring(hw: Hw) -> u64 {
    log_base_of(hw.cmd_buf->0)
}

/// The changes that the IOMMU makes on its own: COMPLETION_WAITs that hv handed it finish, in any
/// order, each once the commands since the previous COMPLETION_WAIT have completed (§2.4.1).
pub open spec fn progress(pre: Hw, post: Hw) -> bool {
    &&& post == Hw { finished: post.finished, ..pre }
    &&& pre.finished.subset_of(post.finished)
    &&& forall|k: int| #[trigger]
        post.finished.contains(k) && !pre.finished.contains(k) ==> 0 <= k < post.submitted.len()
            && decode(post.submitted[k]) matches Some(Cmd::Wait { .. })
}

/// The IOMMU has fetched every command that hv handed it: there are none, or the last of them,
/// a COMPLETION_WAIT, has finished, which the IOMMU fetched after all the others, since it
/// fetches commands in order (§2.4).
pub open spec fn fetched(hw: Hw) -> bool {
    hw.submitted.len() == 0 || hw.finished.contains(hw.submitted.len() - 1)
}

/// `queue` holds the command buffer's frame at `frame`.
pub open spec fn holds_queue<M: TableMem>(queue: &M, frame: u64) -> bool {
    &&& queue.inv()
    &&& queue.contents().contains_key(frame)
    &&& queue.contents()[frame].len() == 2 * SLOTS
}

/// The number of entries from entry `from` up to entry `to`, around the command buffer.
pub open spec fn slots(from: u64, to: u64) -> nat {
    if from <= to {
        (to - from) as nat
    } else {
        (to + SLOTS - from) as nat
    }
}

/// The command in entry `slot` of the command buffer's frame, `frame`.
pub open spec fn slot(frame: Seq<u64>, slot: u64) -> Command {
    Command { lo: frame[2 * slot as int], hi: frame[2 * slot as int + 1] }
}

/// The commands in the entries from `from` up to `to` of the command buffer's frame, `frame`.
pub open spec fn queued(frame: Seq<u64>, from: u64, to: u64) -> Seq<Command> {
    Seq::new(slots(from, to), |i: int| slot(frame, ((from + i) % SLOTS as int) as u64))
}

/// A COMPLETION_WAIT that hv handed the IOMMU, from the `from`th command on, and that has
/// finished, stored `data` at `addr`.
pub open spec fn waited(hw: Hw, from: int, addr: u64, data: u64) -> bool {
    exists|k: int|
        0 <= k < hw.submitted.len() && from <= k && hw.finished.contains(k) && #[trigger] decode(
            hw.submitted[k],
        ) == Some(Cmd::Wait { addr, data })
}

/// Every COMPLETION_WAIT among `cmds`, from the `from`th on, that stores to the word at `addr`
/// stores data below `next`.
pub open spec fn fresh(cmds: Seq<Command>, from: int, addr: u64, next: u64) -> bool {
    forall|k: int|
        #![trigger decode(cmds[k])]
        0 <= k < cmds.len() && from <= k ==> match decode(cmds[k]) {
            Some(Cmd::Wait { addr: a, data }) => a == addr ==> data < next,
            _ => true,
        }
}

/// Every COMPLETION_WAIT that hv handed the IOMMU, and that stores to the word at `addr`, has
/// finished, and so has stored: none of them stores to the word again.
pub open spec fn settled(hw: Hw, addr: u64) -> bool {
    forall|k: int|
        #![trigger decode(hw.submitted[k])]
        0 <= k < hw.submitted.len() ==> match decode(hw.submitted[k]) {
            Some(Cmd::Wait { addr: a, .. }) => a == addr ==> hw.finished.contains(k),
            _ => true,
        }
}

/// Every COMPLETION_WAIT among `cmds` stores to the word at `addr`.
pub open spec fn stores_to(cmds: Seq<Command>, addr: u64) -> bool {
    forall|k: int|
        #![trigger decode(cmds[k])]
        0 <= k < cmds.len() ==> match decode(cmds[k]) {
            Some(Cmd::Wait { addr: a, .. }) => a == addr,
            _ => true,
        }
}

/// The control register that `Regs::turn_on` writes sets IommuEn and CmdBufEn, every bit of
/// `CONTROL_ON`, and none of `CONTROL_OFF`.
pub proof fn lemma_turned_on(read: u64)
    ensures
        control_on(read) & IOMMU_EN != 0,
        control_on(read) & CMD_BUF_EN != 0,
        control_on(read) & CONTROL_ON == CONTROL_ON,
        control_on(read) & CONTROL_OFF == 0,
{
    assert(((read & !0xe3be_e59f_fe03_e018u64) | 0x1407u64) & 1u64 != 0 && ((read
        & !0xe3be_e59f_fe03_e018u64) | 0x1407u64) & 0x1000u64 != 0) by (bit_vector);
    assert(((read & !0xe3be_e59f_fe03_e018u64) | 0x1407u64) & 0x1407u64 == 0x1407u64 && ((read
        & !0xe3be_e59f_fe03_e018u64) | 0x1407u64) & 0xe3be_e59f_fe03_e018u64 == 0) by (bit_vector);
}

} // verus!
