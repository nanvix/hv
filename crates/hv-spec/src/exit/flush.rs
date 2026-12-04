// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The calls that hv handles for a child itself, the enlightenments' fast paths (docs/abi.md,
//! "Enlightenment fast paths"), and the remote TLB flush among them (fast path 1): a VP asks hv to
//! drop the guest translations that other VPs of its partition cached, and the call returns once
//! none of them can still use one cached before it. hv marks the targets (`Partition::stale`),
//! drops a marked VP's cached guest translations as it next enters the VP, which answers every
//! flush that waits for it, and completes a call once no target that it waits for is still in the
//! run that the call found it in. The model has no guest translations, as T4 says of the VPID that
//! children share, so the marks stand for them, and what an entry drops is world-switch's to prove
//! against hv-hwspec.
use vstd::prelude::*;

use hv_abi_verus::hypercall::status;

use super::ExitInfo;
use crate::prim::*;
use crate::state::*;

verus! {

/// A child's call that hv handles itself, as hv-abi-v0 decodes it (`child_call`).
pub enum ChildCall {
    /// A remote flush of the cached guest translations of the partition's VPs `targets`, or of
    /// every VP of the partition if `all`, which completes `reps` reps: the list forms' count.
    Flush { targets: Set<VpIndex>, all: bool, reps: nat },
    /// A call that hv refuses with `status`, which completes `reps` reps.
    Failed { status: nat, reps: nat },
}

/// The call that a child's VP with registers `regs` makes, with the input that hv read from its
/// input page: no bytes for a call that takes its input in registers, and `None` if hv couldn't
/// read the page. hv-abi-v0 defines it.
#[verifier::opaque]
pub open spec fn child_call(regs: Regs, input: Option<Seq<u8>>) -> ChildCall {
    arbitrary::<spec_fn(Regs, Option<Seq<u8>>) -> ChildCall>()(regs, input)
}

/// A VP's state as hv returns from its call with `status`, `reps` reps completed: RAX, or EDX:EAX
/// outside 64-bit mode, holds the TLFS's result, and RIP is past the VMCALL, whose length `info`
/// reports. hv-abi-v0 defines it.
#[verifier::opaque]
pub open spec fn fast_return(regs: Regs, status: nat, reps: nat, info: ExitInfo) -> Regs {
    arbitrary::<spec_fn(Regs, nat, nat, ExitInfo) -> Regs>()(regs, status, reps, info)
}

/// The VPs of partition `part` that a flush of `targets`, or of all its VPs if `all`, reaches:
/// those that exist. hv ignores the indexes of VPs that don't, as KVM does.
pub open spec fn reached(part: Partition, targets: Set<VpIndex>, all: bool) -> Set<VpIndex> {
    if all {
        part.vps.dom()
    } else {
        targets.intersect(part.vps.dom())
    }
}

/// `s` with VP `v`'s mark cleared: hv drops the VP's cached guest translations as it enters it,
/// which answers every flush in progress that waits for the VP. A state without the mark is kept as
/// it is: no flush waits for an unmarked VP, since a flush marks each VP that it waits for.
pub open spec fn fresh(s: State, v: VpRef) -> State {
    let part = s.partitions[v.partition];
    if part.stale.contains(v.index) {
        s.with_partition(
            v.partition,
            Partition {
                stale: part.stale.remove(v.index),
                flushes: part.flushes.map_values(
                    |f: Flush| Flush { targets: f.targets.remove(v.index), ..f },
                ),
                ..part
            },
        )
    } else {
        s
    }
}

/// Child VP `v`'s call `call`, which hv handles itself. A flush marks the VPs that it reaches, `v`
/// among them if it names itself, and waits for the others (`flushed`). A refused call returns at
/// once.
pub open spec fn fast_call(s: State, v: VpRef, call: ChildCall, info: ExitInfo) -> State {
    let part = s.partitions[v.partition];
    match call {
        ChildCall::Flush { targets, all, reps } => {
            let marked = reached(part, targets, all);
            s.with_partition(
                v.partition,
                Partition {
                    stale: part.stale.union(marked),
                    flushes: part.flushes.insert(
                        v.index,
                        Flush { targets: marked.remove(v.index), reps },
                    ),
                    ..part
                },
            )
        },
        ChildCall::Failed { status, reps } => s.with_vp(
            v,
            Vp { regs: fast_return(s.vp(v).regs, status, reps, info), ..s.vp(v) },
        ),
    }
}

/// VP `v`'s flush in partition `part` can complete: each target that it still waits for, which
/// hasn't entered since the call (`fresh`), has stopped running, or is in a flush of its own,
/// which drops its translations before it resumes (`flush_done`). A later flush's mark on a target
/// that entered since doesn't hold the call back.
pub open spec fn flushed(part: Partition, v: VpIndex) -> bool {
    forall|t: VpIndex| #[trigger]
        part.flushes[v].targets.contains(t) ==> {
            ||| !part.vps.contains_key(t)
            ||| part.vps[t].run is Idle
            ||| part.flushes.contains_key(t)
        }
}

/// VP `v`'s flush completes: it returns success, with the reps that it completes, and `v`, marked
/// if it named itself or another flush named it, drops its cached guest translations as hv resumes
/// it.
pub open spec fn flush_done(s: State, v: VpRef, info: ExitInfo) -> State {
    let part = s.partitions[v.partition];
    let reps = part.flushes[v.index].reps;
    let t = s.with_partition(
        v.partition,
        Partition { flushes: part.flushes.remove(v.index), ..part },
    );
    fresh(
        t.with_vp(
            v,
            Vp { regs: fast_return(s.vp(v).regs, status::SUCCESS.0 as nat, reps, info), ..s.vp(v) },
        ),
        v,
    )
}

} // verus!
