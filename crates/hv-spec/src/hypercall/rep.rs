// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Rep calls (§4.8): every rep is a transition of its own, and each execution of VMCALL runs the
//! reps from the rep start index up to where hv stops or the call completes.
use vstd::prelude::*;

use super::*;

pub mod proofs;

verus! {

/// Rep `r` is valid in `s`: it can succeed. An unmap rep is valid for every guest frame of a child,
/// and skips one that isn't mapped: OpenVMM unmaps ranges with holes, and unmapping must not fail.
/// Large pages are never split, so a 4 KiB unmap or protect inside one fails, and a large unmap
/// is valid at every aligned guest frame. A withdraw rep is valid while the pool has a free frame.
pub open spec fn rep_valid(s: State, r: Rep) -> bool {
    match r {
        Rep::Deposit { frame } => memory::deposit_valid(s, frame),
        Rep::Withdraw => exists|f: Frame| memory::withdraw_valid(s, f),
        Rep::MapGpa { partition, gfn, frame, perms, large } => if large {
            memory::map_large_valid(s, partition, gfn, frame, perms)
        } else {
            memory::map_valid(s, partition, gfn, frame, perms)
        },
        Rep::UnmapGpa { partition, gfn, large } => if large {
            memory::unmap_large_valid(s, partition, gfn)
        } else {
            s.is_child(partition) && !memory::in_large(s, partition, gfn)
        },
        Rep::ProtectGpa { partition, gfn, perms, large } => if large {
            memory::protect_large_valid(s, partition, gfn, perms)
        } else {
            memory::unmap_valid(s, partition, gfn) && !memory::in_large(s, partition, gfn)
                && perms.wf()
        },
        Rep::QueryGpa { partition, gfn: _ } => s.partitions.contains_key(partition),
    }
}

/// Rep `r` succeeds in `s` with output `out`. hv picks the frame that a withdraw rep returns, from
/// the free pool frames; every other valid rep has one output.
pub open spec fn rep_ok(s: State, r: Rep, out: Output) -> bool {
    match r {
        Rep::Withdraw => out is Frame && memory::withdraw_valid(s, out->frame),
        _ => rep_valid(s, r) && out == rep_output(s, r),
    }
}

/// The reps that may need hv metadata. Withdrawing never does: the root-EPT and identity-domain
/// tables that the frame's deposit split stay, so returning it allocates nothing, and the root
/// never deposits frames in order to withdraw some. Unmapping and protecting never do either, so
/// unmapping whole mappings never fails, as OpenVMM requires: hv never splits a large page, since
/// a 4 KiB unmap or protect inside one fails.
pub open spec fn rep_needs_memory(r: Rep) -> bool {
    r is Deposit || r is MapGpa
}

/// The effect of rep `r` on `s`, where it succeeded with output `out`.
pub open spec fn rep_effect(s: State, r: Rep, out: Output) -> State {
    match r {
        Rep::Deposit { frame } => memory::deposit(s, frame),
        Rep::Withdraw => memory::withdraw(s, out->frame),
        Rep::MapGpa { partition, gfn, frame, perms, large } => if large {
            memory::map_large(s, partition, gfn, frame, perms)
        } else {
            memory::map(s, partition, gfn, frame, perms)
        },
        Rep::UnmapGpa { partition, gfn, large } => if large {
            if memory::maps_any(s, partition, gfn) {
                memory::unmap_large(s, partition, gfn)
            } else {
                s
            }
        } else if memory::unmap_valid(s, partition, gfn) {
            memory::unmap(s, partition, gfn)
        } else {
            s
        },
        Rep::ProtectGpa { partition, gfn, perms, large } => if large {
            memory::protect_large(s, partition, gfn, perms)
        } else {
            memory::protect(s, partition, gfn, perms)
        },
        Rep::QueryGpa { partition: _, gfn: _ } => s,
    }
}

/// The output of valid rep `r` in `s`, for the reps whose output hv doesn't pick.
pub open spec fn rep_output(s: State, r: Rep) -> Output {
    match r {
        Rep::QueryGpa { partition, gfn } => Output::Mapping {
            mapping: if s.aspace(partition).contains_key(gfn) {
                Some(s.aspace(partition)[gfn])
            } else {
                None
            },
        },
        _ => Output::None,
    }
}

/// Reps `from` to `to` (excluded) of `reps` all succeed from `s`, one after the other, with outputs
/// `outs`: rep `from` with `outs[0]`, and so on.
pub open spec fn reps_succeed(
    s: State,
    reps: Seq<Rep>,
    outs: Seq<Output>,
    from: nat,
    to: nat,
) -> bool
    decreases to - from,
{
    if from < to {
        rep_ok(s, reps[from as int], outs[0]) && reps_succeed(
            rep_effect(s, reps[from as int], outs[0]),
            reps,
            outs.drop_first(),
            from + 1,
            to,
        )
    } else {
        true
    }
}

/// `s` after reps `from` to `to` (excluded) of `reps`, with outputs `outs`.
pub open spec fn after_reps(
    s: State,
    reps: Seq<Rep>,
    outs: Seq<Output>,
    from: nat,
    to: nat,
) -> State
    decreases to - from,
{
    if from < to {
        after_reps(rep_effect(s, reps[from as int], outs[0]), reps, outs.drop_first(), from + 1, to)
    } else {
        s
    }
}

/// An execution of rep call `reps` from rep `start` on, by the root VP on `cpu` with a VMCALL
/// `len` bytes long. hv completes the reps up to `outcome.reps`, one after the other, with the
/// outputs in `outcome.out`. Then it either stops early, after at least one rep so that the root's
/// re-executions make progress, or it completes the call: with `Success` once no rep is left, or
/// with the status of the next rep, `Invalid` exactly when that rep isn't valid, and otherwise
/// possibly `InsufficientMemory` if it needs hv metadata. A failed rep has no effect, and the reps
/// before it keep theirs.
pub open spec fn rep_call(
    pre: State,
    post: State,
    cpu: CpuId,
    reps: Seq<Rep>,
    start: nat,
    outcome: Outcome,
    len: nat,
) -> bool {
    let end = outcome.reps;
    let mid = after_reps(pre, reps, outcome.out, start, end);
    &&& start + outcome.out.len() == end
    &&& reps_succeed(pre, reps, outcome.out, start, end)
    &&& post == returned(mid, cpu, outcome, len)
    &&& match outcome.status {
        None => start < end < reps.len(),
        Some(Status::Success) => end == reps.len(),
        Some(Status::Invalid { code }) => {
            &&& end < reps.len()
            &&& !rep_valid(mid, reps[end as int])
            &&& rep_explains(mid, reps[end as int], code)
        },
        Some(Status::InsufficientMemory) => {
            &&& end < reps.len()
            &&& rep_valid(mid, reps[end as int])
            &&& rep_needs_memory(reps[end as int])
        },
    }
}

} // verus!
