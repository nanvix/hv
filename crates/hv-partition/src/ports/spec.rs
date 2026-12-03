// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::*;
use hv_spec::state::*;
use vstd::prelude::*;

use super::*;

verus! {

impl View for Rights {
    type V = Perms;

    open spec fn view(&self) -> Perms {
        Perms { read: self.read, write: self.write, execute: self.execute }
    }
}

/// The partition that a CPU in state `cpu` runs.
pub open spec fn running(cpu: Cpu) -> PartitionId {
    match cpu.mode {
        CpuMode::Root => ROOT,
        CpuMode::Child { vp, .. } => vp.partition,
    }
}

/// `cpus` once every CPU that runs partition `p` has flushed it, recording `generation`.
pub open spec fn invalidated(cpus: Map<CpuId, Cpu>, p: PartitionId, generation: nat) -> Map<
    CpuId,
    Cpu,
> {
    Map::new(
        cpus.dom(),
        |c: CpuId|
            if running(cpus[c]) == p {
                cpus[c].flush(p, generation)
            } else {
                cpus[c]
            },
    )
}

/// `cpus` once every CPU has flushed partition `p`, recording `generation`.
pub open spec fn retired(cpus: Map<CpuId, Cpu>, p: PartitionId, generation: nat) -> Map<
    CpuId,
    Cpu,
> {
    Map::new(cpus.dom(), |c: CpuId| cpus[c].flush(p, generation))
}

/// The pool frames of `m` that hold metadata of partition `p`.
pub open spec fn pool_of(m: Map<Frame, FrameState>, p: PartitionId) -> Set<Frame> {
    m.dom().filter(|f: Frame| m[f] == (FrameState::HvPool { user: Some(p) }))
}

/// `after` is `before` once partition `p`'s tables change from `from` to `to`: the frames that
/// join them come from the free pool, the frames that leave them return to it, and no other frame
/// changes.
pub open spec fn retabled(
    before: Map<Frame, FrameState>,
    after: Map<Frame, FrameState>,
    p: PartitionId,
    from: Set<Frame>,
    to: Set<Frame>,
) -> bool {
    &&& after.dom() == before.dom()
    &&& forall|f: Frame|
        #![trigger after[f]]
        after.contains_key(f) ==> after[f] == if to.contains(f) && !from.contains(f) {
            FrameState::HvPool { user: Some(p) }
        } else if from.contains(f) && !to.contains(f) {
            FrameState::HvPool { user: None }
        } else {
            before[f]
        }
    &&& forall|f: Frame| #[trigger]
        to.contains(f) && !from.contains(f) ==> before.contains_key(f) && before[f] == (
        FrameState::HvPool { user: None })
}

} // verus!
