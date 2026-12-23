// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Failure statuses (docs/abi.md): the status that says why a call or a rep isn't valid. Each
//! status names one of the preconditions that hv-spec's `valid` and `rep_valid` hold, as hv-abi's
//! docs list them, and explains a failure when that precondition fails. A call that fails several
//! may return any of their statuses. A status looks at frames only by whether the root reaches
//! them and whether they're in use, never at which partition a pool frame's metadata serves.
use vstd::prelude::*;

use hv_abi_verus::hypercall::{Status as AbiStatus, status};
use hv_abi_verus::partition::property;

use super::U64_RANGE;
use super::decode::root_ram;
use crate::hypercall::fast_path::{hypercall_policy_valid, msr_policy_valid, needs_met};
use crate::hypercall::interrupt::input_valid;
use crate::hypercall::memory::{in_large, in_page, max_gfn, withdraw_valid};
use crate::hypercall::partition::{handleable_msrs, has_room};
use crate::hypercall::vp::{cpuid_allowed_in, max_vps, pkru_saved, state_valid, values_valid};
use crate::hypercall::{Call, Rep, StatsScope};
use crate::prim::*;
use crate::state::*;

pub mod proofs;

verus! {

/// `code` is status `st`.
pub open spec fn is(code: nat, st: AbiStatus) -> bool {
    code == st.0 as nat
}

/// Frame `f` is in use: shared with a child, or a VP's run page.
pub open spec fn in_use(s: State, f: Frame) -> bool {
    (s.frames.contains_key(f) && s.frames[f] is Shared) || s.in_run_page(f)
}

/// Status `code` says why frame `f` can't leave the root's hands: it isn't root RAM, or it's in
/// use.
pub open spec fn frame_unusable(s: State, f: Frame, code: nat) -> bool {
    ||| is(code, status::ACCESS_DENIED) && !root_ram(s, f)
    ||| is(code, status::OBJECT_IN_USE) && in_use(s, f)
}

/// Status `code` says that `p` isn't a child.
pub open spec fn not_child(s: State, p: PartitionId, code: nat) -> bool {
    is(code, status::INVALID_PARTITION_ID) && !s.is_child(p)
}

/// Status `code` says why `p` isn't a child in setup.
pub open spec fn not_in_setup(s: State, p: PartitionId, code: nat) -> bool {
    ||| not_child(s, p, code)
    ||| is(code, status::INVALID_PARTITION_STATE) && s.is_child(p) && !(
    s.partitions[p].phase is Setup)
}

/// Status `code` says that child `p` has no VP `v`.
pub open spec fn no_vp(s: State, v: VpRef, code: nat) -> bool {
    is(code, status::INVALID_VP_INDEX) && s.is_child(v.partition) && !s.has_vp(v)
}

/// `v` is a VP of a child.
pub open spec fn child_vp(s: State, v: VpRef) -> bool {
    s.is_child(v.partition) && s.has_vp(v)
}

/// Status `code` says why `v` isn't an idle VP of a child.
pub open spec fn not_idle_child_vp(s: State, v: VpRef, code: nat) -> bool {
    ||| not_child(s, v.partition, code)
    ||| no_vp(s, v, code)
    ||| is(code, status::INVALID_VP_STATE) && child_vp(s, v) && !(s.vp(v).run is Idle)
}

/// Event `event` is one that hv injects: an NMI (vector 2) or an external interrupt.
pub open spec fn event_valid(event: Option<nat>) -> bool {
    match event {
        Some(vector) => vector == 2 || 16 <= vector <= 255,
        None => true,
    }
}

/// The status of a CPUID entry for `key` that sets a feature that hv can't virtualize, or that the
/// child's stage doesn't have (`hypercall::vp::cpuid_allowed_in`): XSAVE features are in leaf
/// 0Dh.
pub open spec fn cpuid_status(key: CpuidKey) -> AbiStatus {
    if key.leaf == 0xd {
        status::CPUID_XSAVE_FEATURE_VALIDATION_ERROR
    } else {
        status::CPUID_FEATURE_VALIDATION_ERROR
    }
}

/// Whether status `code` says why the partition call `call` isn't valid in `s`. hv creates no child
/// once it holds its most partitions, the root's included, and says so with `NO_RESOURCES`, which
/// a deposit can't fix (an owner decision).
pub open spec fn partition_explains(s: State, call: Call, code: nat) -> bool {
    match call {
        Call::CreatePartition { apic } => {
            ||| is(code, status::NO_RESOURCES) && !has_room(s)
            ||| is(code, status::INVALID_PARAMETER) && apic && !s.platform.apic
        },
        Call::DeletePartition { partition } => {
            ||| not_child(s, partition, code)
            ||| is(code, status::OBJECT_IN_USE) && s.is_child(partition) && !(s.aspace(
                partition,
            ).is_empty() && s.partitions[partition].vps.is_empty())
        },
        Call::GetProperty { partition, prop } => {
            ||| is(code, status::INVALID_PARTITION_ID) && !s.partitions.contains_key(partition)
            ||| is(code, status::UNKNOWN_PROPERTY) && s.partitions.contains_key(partition)
                && !s.partitions[partition].props.contains_key(prop)
        },
        Call::SetProperty { partition, prop, value } => {
            let part = s.partitions[partition];
            let frequency = prop == property::APIC_FREQUENCY.0 as nat;
            ||| not_in_setup(s, partition, code)
            ||| is(code, status::UNKNOWN_PROPERTY) && prop != property::TSC_OFFSET.0 as nat
                && !frequency
            ||| is(code, status::PROPERTY_VALUE_OUT_OF_RANGE) && prop
                == property::TSC_OFFSET.0 as nat && !(0 <= value < U64_RANGE)
            ||| is(code, status::PROPERTY_VALUE_OUT_OF_RANGE) && frequency && !(0 <= value
                < s.platform.tsc_frequency)
            ||| is(code, status::FEATURE_UNAVAILABLE) && frequency && s.is_child(partition)
                && !part.apic
            ||| is(code, status::OBJECT_IN_USE) && frequency && s.is_child(partition)
                && !part.vps.is_empty()
        },
        Call::SetMsrPolicy { partition, msrs } => {
            ||| not_in_setup(s, partition, code)
            ||| is(code, status::INVALID_PARAMETER) && !msrs.subset_of(handleable_msrs())
            ||| is(code, status::INVALID_PARAMETER) && s.is_child(partition) && !msr_policy_valid(
                s,
                partition,
                msrs,
            )
        },
        Call::SetHypercallPolicy { partition, codes } => {
            ||| not_in_setup(s, partition, code)
            ||| is(code, status::INVALID_PARAMETER) && s.is_child(partition)
                && !hypercall_policy_valid(s, partition, codes)
        },
        Call::FinalizePartition { partition } => {
            ||| not_in_setup(s, partition, code)
            ||| is(code, status::INVALID_PARAMETER) && s.is_child(partition) && !needs_met(
                s.partitions[partition],
            )
            ||| is(code, status::INVALID_PARAMETER) && s.is_child(partition)
                && !crate::abi::apic::ids_unique(s.partitions[partition])
        },
        _ => false,
    }
}

/// Whether status `code` says why the VP or policy call `call` isn't valid in `s`.
pub open spec fn vp_explains(s: State, call: Call, code: nat) -> bool {
    match call {
        Call::CreateVp { vp: v, run_page } => {
            ||| not_in_setup(s, v.partition, code)
            ||| is(code, status::INVALID_VP_INDEX) && v.index >= max_vps()
            ||| is(code, status::OBJECT_IN_USE) && child_vp(s, v)
            ||| exists|f: Frame| #[trigger] run_page.contains(f) && frame_unusable(s, f, code)
        },
        Call::DispatchVp { vp: v, dirty, event, window, inputs_wf } => {
            let merged = s.vp(v).regs.union_prefer_right(dirty);
            ||| not_idle_child_vp(s, v, code)
            ||| is(code, status::INVALID_PARAMETER) && !inputs_wf
            ||| is(code, status::INVALID_PARTITION_STATE) && s.is_child(v.partition) && !(
            s.partitions[v.partition].phase is Finalized)
            ||| is(code, status::INVALID_VP_STATE) && child_vp(s, v) && s.vp(v).activity is Shutdown
            ||| is(code, status::INVALID_PARAMETER) && !event_valid(event)
            ||| is(code, status::INVALID_REGISTER_VALUE) && child_vp(s, v) && !(values_valid(
                s.vp(v),
                dirty,
            ) && state_valid(
                s.platform,
                merged,
                crate::hypercall::vp::entry_activity(s.partitions[v.partition], s.vp(v)),
            ) && crate::hypercall::vp::latched_valid(s, v, dirty, event, window))
        },
        Call::SetVpState { vp: v, regs, activity: _ } => {
            ||| not_idle_child_vp(s, v, code)
            ||| is(code, status::INVALID_REGISTER_VALUE) && child_vp(s, v) && !(values_valid(
                s.vp(v),
                crate::abi::apic::checked(s.partitions[v.partition].apic, regs),
            ) && crate::hypercall::vp::page_regs_valid(s.partitions[v.partition], regs))
        },
        Call::SetVpCpuid { vp: v, entries } => {
            let apic = s.partitions[v.partition].apic;
            ||| not_in_setup(s, v.partition, code)
            ||| no_vp(s, v, code)
            ||| s.is_child(v.partition) && exists|k: CpuidKey| #[trigger]
                entries.contains_key(k) && !cpuid_allowed_in(apic, k, entries[k]) && is(
                    code,
                    cpuid_status(k),
                )
            ||| is(code, status::CPUID_XSAVE_FEATURE_VALIDATION_ERROR) && s.has_vp(v)
                && !pkru_saved(s.vp(v).cpuid.union_prefer_right(entries))
        },
        Call::DeleteVp { vp: v } => not_idle_child_vp(s, v, code),
        Call::GetVpState { vp: v, ids: _, dirty: _ } => not_idle_child_vp(s, v, code),
        Call::TranslateGva { vp: v, .. } => not_idle_child_vp(s, v, code),
        Call::AssertInterrupt { vp: v, vector, .. } => {
            ||| not_child(s, v.partition, code)
            ||| no_vp(s, v, code)
            ||| is(code, status::INVALID_PARAMETER) && !(vector == 2 || 16 <= vector <= 255)
        },
        Call::AssertVirtualInterrupt { partition, kind, logical, vector, .. } => {
            ||| not_child(s, partition, code)
            ||| is(code, status::FEATURE_UNAVAILABLE) && s.is_child(partition)
                && !s.partitions[partition].apic
            ||| is(code, status::INVALID_PARAMETER) && !input_valid(kind, logical, vector)
        },
        _ => false,
    }
}

/// Whether status `code` says why simple call `call` isn't valid in `s`
/// (`hypercall::explains`). `GetSupportedCpuid`, `LogRead`, and the hv-wide `Stats` (hv's
/// counters, its exits', and its frame census) are always valid.
pub open spec fn call_explains(s: State, call: Call, code: nat) -> bool {
    match call {
        Call::Stats { scope } => match scope {
            StatsScope::Hv => false,
            StatsScope::Partition { partition } => not_child(s, partition, code),
            StatsScope::Vp { vp: v } => not_child(s, v.partition, code) || no_vp(s, v, code),
            StatsScope::Exits => false,
            StatsScope::Frames => false,
        },
        _ => partition_explains(s, call, code) || vp_explains(s, call, code),
    }
}

/// Status `code` says why the 4 KiB map rep of guest page `g` of `p` to frame `f` isn't valid.
pub open spec fn map_explains(
    s: State,
    p: PartitionId,
    g: Gfn,
    f: Frame,
    perms: Perms,
    code: nat,
) -> bool {
    ||| not_child(s, p, code)
    ||| is(code, status::INVALID_PARAMETER) && !(perms.wf() && g < max_gfn())
    ||| is(code, status::OBJECT_IN_USE) && s.is_child(p) && s.aspace(p).contains_key(g)
    ||| frame_unusable(s, f, code)
}

/// Status `code` says why the large map rep of the large page at guest page `g` of `p` to the
/// frames from `f` isn't valid: a misaligned or out-of-range page, a mapped guest page in it, or
/// a frame of it that can't leave the root's hands.
pub open spec fn map_large_explains(
    s: State,
    p: PartitionId,
    g: Gfn,
    f: Frame,
    perms: Perms,
    code: nat,
) -> bool {
    ||| not_child(s, p, code)
    ||| is(code, status::INVALID_PARAMETER) && !(perms.wf() && g % LARGE_PAGE_FRAMES == 0 && f
        % LARGE_PAGE_FRAMES == 0 && g + LARGE_PAGE_FRAMES <= max_gfn())
    ||| is(code, status::OBJECT_IN_USE) && s.is_child(p) && exists|x: Gfn| #[trigger]
        s.aspace(p).contains_key(x) && in_page(g, x)
    ||| exists|h: Frame| #[trigger] in_page(f, h) && frame_unusable(s, h, code)
}

/// Whether status `code` says why rep `r` isn't valid in `s` (`hypercall::rep_explains`). Only a
/// withdraw rep's status looks at the pool: it fails when no pool frame is free. A 4 KiB unmap or
/// protect inside a large page fails with `INVALID_PARAMETER`, since it would split it, and so
/// does a misaligned large rep.
pub open spec fn rep_call_explains(s: State, r: Rep, code: nat) -> bool {
    match r {
        Rep::Deposit { frame } => frame_unusable(s, frame, code),
        Rep::Withdraw => is(code, status::NO_RESOURCES) && !exists|f: Frame| withdraw_valid(s, f),
        Rep::MapGpa { partition, gfn, frame, perms, large } => if large {
            map_large_explains(s, partition, gfn, frame, perms, code)
        } else {
            map_explains(s, partition, gfn, frame, perms, code)
        },
        Rep::UnmapGpa { partition, gfn, large } => {
            ||| not_child(s, partition, code)
            ||| is(code, status::INVALID_PARAMETER) && s.is_child(partition) && if large {
                gfn % LARGE_PAGE_FRAMES != 0
            } else {
                in_large(s, partition, gfn)
            }
        },
        Rep::ProtectGpa { partition, gfn, perms, large } => {
            ||| not_child(s, partition, code)
            ||| is(code, status::INVALID_PARAMETER) && !(perms.wf() && (!s.is_child(partition)
                || if large {
                s.partitions[partition].large.contains(gfn)
            } else {
                s.aspace(partition).contains_key(gfn) && !in_large(s, partition, gfn)
            }))
        },
        Rep::QueryGpa { partition, gfn: _ } => {
            is(code, status::INVALID_PARTITION_ID) && !s.partitions.contains_key(partition)
        },
    }
}

} // verus!
