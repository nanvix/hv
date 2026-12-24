// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.
use hv_abi_verus::hypercall::{PAGE_SIZE, Status, status as code};
use hv_hypercall::call::spec::{simple_ran, simple_wrote};
use hv_hypercall::handler::spec::vp_class;
use hv_hypercall::vmcall::VmcallRegs;
use hv_spec::abi::apic::checked;
use hv_spec::abi::decode::policy::{cpuid_entry_result, cpuid_key};
use hv_spec::abi::decode::{Inputs, decode, generic_failure, le_u32, le_u128};
use hv_spec::abi::encode::le_bytes;
use hv_spec::abi::explain::in_use;
use hv_spec::hypercall::fast_path::{hypercall_policy_valid, msr_policy_valid};
use hv_spec::hypercall::memory::in_large;
use hv_spec::hypercall::partition::{handleable_msrs, has_room, in_setup};
use hv_spec::hypercall::vp::{
    cpuid_allowed_in, max_vps, page_regs_valid, pkru_saved, values_valid,
};
use hv_spec::hypercall::{Call, Output, Rep, StatsScope};
use hv_spec::prim::{Frame, LARGE_PAGE_FRAMES, VpRef};
use hv_spec::state::{CpuidKey, State};
use hv_spec::system::lock::{runs_lag, runs_settle};
use vstd::prelude::*;

use crate::partition::spec::{map_refused, root_ram};
use crate::partition::{APIC_FREQUENCY, Error, Reason, TSC_OFFSET};

verus! {

/// The ABI status of failure `e`: the status of the precondition that failed, or a lack of hv
/// memory.
pub open spec fn status(e: Error) -> Status {
    match e {
        Error::Invalid(Reason::Partition) => code::INVALID_PARTITION_ID,
        Error::Invalid(Reason::State) => code::INVALID_PARTITION_STATE,
        Error::Invalid(Reason::Property) => code::UNKNOWN_PROPERTY,
        Error::Invalid(Reason::Value) => code::PROPERTY_VALUE_OUT_OF_RANGE,
        Error::Invalid(Reason::Feature) => code::FEATURE_UNAVAILABLE,
        Error::Invalid(Reason::Parameter) => code::INVALID_PARAMETER,
        Error::Invalid(Reason::InUse) => code::OBJECT_IN_USE,
        Error::Invalid(Reason::Access) => code::ACCESS_DENIED,
        Error::Invalid(Reason::NoResources) => code::NO_RESOURCES,
        Error::Invalid(Reason::VpIndex) => code::INVALID_VP_INDEX,
        Error::Invalid(Reason::VpState) => code::INVALID_VP_STATE,
        Error::Invalid(Reason::RegisterValue) => code::INVALID_REGISTER_VALUE,
        Error::Invalid(Reason::Cpuid) => code::CPUID_FEATURE_VALIDATION_ERROR,
        Error::Invalid(Reason::CpuidXsave) => code::CPUID_XSAVE_FEATURE_VALIDATION_ERROR,
        Error::Invalid(Reason::Buffer) => code::INSUFFICIENT_BUFFER,
        Error::InsufficientMemory => code::INSUFFICIENT_MEMORY,
    }
}

/// The ABI status of result `r` of a call without an output.
pub open spec fn result_status(r: Result<(), Error>) -> Status {
    match r {
        Ok(()) => code::SUCCESS,
        Err(e) => status(e),
    }
}

/// The MSR range at index `k` of a SET_MSR_POLICY input page `p`: its first MSR and its last.
pub open spec fn range_at(p: Seq<u8>, k: int) -> (u32, u32) {
    (le_u32(p, 16 + 8 * k), le_u32(p, 16 + 8 * k + 4))
}

/// The CPUID entry at index `k` of a SET_VP_CPUID input page `p`: its key and its results.
pub open spec fn entry_at(p: Seq<u8>, k: int) -> (CpuidKey, (nat, nat, nat, nat)) {
    (cpuid_key(p, 16 + 32 * k), cpuid_entry_result(p, 16 + 32 * k))
}

/// The `RegisterAssoc` at index `k` of a SET_VP_REGISTERS input page `p`: its name and its value.
pub open spec fn assoc_at(p: Seq<u8>, k: int) -> (u32, u128) {
    (le_u32(p, 16 + 32 * k), le_u128(p, 16 + 32 * k + 16))
}

/// The query at index `k` of a GET_SUPPORTED_CPUID input page `p`: its leaf and its subleaf.
pub open spec fn query_at(p: Seq<u8>, k: int) -> (nat, nat) {
    (le_u32(p, 8 + 8 * k) as nat, le_u32(p, 12 + 8 * k) as nat)
}

/// The 16 bytes of CPUID results `r`, as GET_SUPPORTED_CPUID writes them: EAX, EBX, ECX, and EDX.
pub open spec fn result_bytes(r: [u32; 4]) -> Seq<u8> {
    le_bytes(r[0] as nat, 4) + le_bytes(r[1] as nat, 4) + le_bytes(r[2] as nat, 4) + le_bytes(
        r[3] as nat,
        4,
    )
}

/// What `reason` says about `s` when the table refuses a call that needs VP `v` idle: `v` isn't a
/// child's VP, or a dispatch runs it.
pub open spec fn idle_refused(s: State, v: VpRef, reason: Reason) -> bool {
    match reason {
        Reason::Partition => !s.is_child(v.partition),
        Reason::VpIndex => s.is_child(v.partition) && !s.has_vp(v),
        Reason::VpState => s.is_child(v.partition) && s.has_vp(v) && !(s.vp(v).run is Idle),
        _ => false,
    }
}

/// What `reason` says about `s` when the table refuses call `call`.
pub open spec fn refused(s: State, call: Call, reason: Reason) -> bool {
    match call {
        Call::CreatePartition { apic } => match reason {
            Reason::NoResources => !has_room(s),
            Reason::Parameter => apic && !s.platform.apic,
            _ => false,
        },
        Call::DeletePartition { partition } => match reason {
            Reason::Partition => !s.is_child(partition),
            Reason::InUse => s.is_child(partition),
            _ => false,
        },
        Call::GetProperty { partition, prop: _ } => match reason {
            Reason::Partition => !s.partitions.contains_key(partition),
            Reason::Property => s.partitions.contains_key(partition),
            _ => false,
        },
        Call::SetProperty { partition, prop, value } => match reason {
            Reason::Partition => !s.is_child(partition),
            Reason::State => s.is_child(partition) && s.partitions[partition].phase is Finalized,
            Reason::Property => in_setup(s, partition) && prop != TSC_OFFSET as nat && prop
                != APIC_FREQUENCY as nat,
            Reason::Feature => in_setup(s, partition) && prop == APIC_FREQUENCY as nat
                && !s.partitions[partition].apic,
            Reason::InUse => in_setup(s, partition) && prop == APIC_FREQUENCY as nat
                && !s.partitions[partition].vps.is_empty(),
            Reason::Value => in_setup(s, partition) && prop == APIC_FREQUENCY as nat && value
                >= s.platform.tsc_frequency,
            _ => false,
        },
        Call::FinalizePartition { partition } => match reason {
            Reason::Partition => !s.is_child(partition),
            Reason::State => s.is_child(partition) && s.partitions[partition].phase is Finalized,
            Reason::Parameter => in_setup(s, partition) && !(
            hv_spec::hypercall::fast_path::needs_met(s.partitions[partition])
                && hv_spec::abi::apic::ids_unique(s.partitions[partition])),
            _ => false,
        },
        Call::SetMsrPolicy { partition, msrs } => match reason {
            Reason::Partition => !s.is_child(partition),
            Reason::State => s.is_child(partition) && s.partitions[partition].phase is Finalized,
            Reason::Parameter => in_setup(s, partition) && !(msrs.subset_of(handleable_msrs())
                && msr_policy_valid(s, partition, msrs)),
            _ => false,
        },
        Call::SetHypercallPolicy { partition, codes } => match reason {
            Reason::Partition => !s.is_child(partition),
            Reason::State => s.is_child(partition) && s.partitions[partition].phase is Finalized,
            Reason::Parameter => in_setup(s, partition) && !hypercall_policy_valid(
                s,
                partition,
                codes,
            ),
            _ => false,
        },
        Call::CreateVp { vp: v, run_page } => match reason {
            Reason::Partition => !s.is_child(v.partition),
            Reason::State => s.is_child(v.partition)
                && s.partitions[v.partition].phase is Finalized,
            Reason::VpIndex => v.index >= max_vps(),
            Reason::InUse => (s.is_child(v.partition) && s.has_vp(v)) || exists|f: Frame|
             #[trigger]
                run_page.contains(f) && in_use(s, f),
            Reason::Access => exists|f: Frame| #[trigger] run_page.contains(f) && !root_ram(s, f),
            _ => false,
        },
        Call::AssertInterrupt { vp: v, .. } => match reason {
            Reason::Partition => !s.is_child(v.partition),
            Reason::VpIndex => s.is_child(v.partition) && !s.has_vp(v),
            _ => false,
        },
        Call::SetVpCpuid { vp: v, entries } => match reason {
            Reason::Partition => !s.is_child(v.partition),
            Reason::State => s.is_child(v.partition)
                && s.partitions[v.partition].phase is Finalized,
            Reason::VpIndex => in_setup(s, v.partition) && !s.has_vp(v),
            Reason::Cpuid => s.is_child(v.partition) && exists|key: CpuidKey| #[trigger]
                entries.contains_key(key) && !cpuid_allowed_in(
                    s.partitions[v.partition].apic,
                    key,
                    entries[key],
                ) && key.leaf != 0xd,
            Reason::CpuidXsave => (s.is_child(v.partition) && exists|key: CpuidKey| #[trigger]
                entries.contains_key(key) && !cpuid_allowed_in(
                    s.partitions[v.partition].apic,
                    key,
                    entries[key],
                ) && key.leaf == 0xd) || (s.has_vp(v) && !pkru_saved(
                s.vp(v).cpuid.union_prefer_right(entries),
            )),
            _ => false,
        },
        Call::DeleteVp { vp: v } => idle_refused(s, v, reason),
        Call::GetVpState { vp: v, ids: _, dirty: _ } => idle_refused(s, v, reason),
        Call::TranslateGva { vp: v, .. } => idle_refused(s, v, reason),
        Call::SetVpState { vp: v, regs, activity: _ } => match reason {
            Reason::RegisterValue => s.is_child(v.partition) && s.has_vp(v) && !(values_valid(
                s.vp(v),
                checked(s.partitions[v.partition].apic, regs),
            ) && page_regs_valid(s.partitions[v.partition], regs)),
            _ => idle_refused(s, v, reason),
        },
        _ => false,
    }
}

/// What `reason` says about `s` when the table refuses a Stats call of `scope`: the scope names a
/// partition that isn't a child, or a VP that the child doesn't have.
pub open spec fn stats_refused(s: State, scope: StatsScope, reason: Reason) -> bool {
    match scope {
        StatsScope::Hv => false,
        StatsScope::Partition { partition } => reason == Reason::Partition && !s.is_child(
            partition,
        ),
        StatsScope::Vp { vp: v } => match reason {
            Reason::Partition => !s.is_child(v.partition),
            Reason::VpIndex => s.is_child(v.partition) && !s.has_vp(v),
            _ => false,
        },
        StatsScope::Exits => false,
        StatsScope::Frames => false,
    }
}

/// What `reason` says about `s` when the table refuses rep `r`.
pub open spec fn rep_refused(s: State, r: Rep, reason: Reason) -> bool {
    match r {
        Rep::Deposit { frame } => match reason {
            Reason::InUse => (s.frames.contains_key(frame) && s.frames[frame] is Shared)
                || s.in_run_page(frame),
            Reason::Access => !root_ram(s, frame),
            _ => false,
        },
        Rep::Withdraw => reason == Reason::NoResources,
        Rep::MapGpa { partition, gfn, frame, perms, large } => map_refused(
            s,
            partition,
            gfn,
            frame,
            perms,
            large,
            reason,
        ),
        Rep::UnmapGpa { partition, gfn, large } => match reason {
            Reason::Partition => !s.is_child(partition),
            Reason::Parameter => s.is_child(partition) && if large {
                gfn % LARGE_PAGE_FRAMES != 0
            } else {
                in_large(s, partition, gfn)
            },
            _ => false,
        },
        Rep::ProtectGpa { partition, gfn: _, perms: _, large: _ } => match reason {
            Reason::Partition => !s.is_child(partition),
            Reason::Parameter => s.is_child(partition),
            _ => false,
        },
        Rep::QueryGpa { partition: _, gfn: _ } => reason == Reason::Partition,
    }
}

/// The VMCALL with registers `regs` makes a VP call but DispatchVp, a translation or event call,
/// or a policy call (classes 2 to 4), which passed the generic checks in `s`.
pub open spec fn vp_checked(s: State, regs: VmcallRegs) -> bool {
    &&& vp_class(regs.rcx)
    &&& forall|i: Inputs|
        i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8 ==> #[trigger] generic_failure(
            s,
            i,
        ) is None
}

/// What `VpCalls::vp_call` ensures of the call that VMCALL registers `regs` and input page `input`
/// make from CPU `cpu` in `pre`, which returned `r` (as `vp_call` returns it) and left `page` in
/// the output buffer, but the components' refinement.
pub open spec fn vp_ran(
    pre: State,
    cpu: nat,
    regs: VmcallRegs,
    input: Seq<u8>,
    page: Seq<u8>,
    r: (Status, usize, Ghost<State>, Ghost<Output>, Ghost<State>, Ghost<State>),
) -> bool {
    &&& r.1 <= PAGE_SIZE
    &&& runs_settle(pre, r.4@, cpu)
    &&& r.5@ == r.2@ || runs_lag(r.2@, r.5@, cpu)
    &&& exists|i: Inputs|
        {
            &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8
            &&& i.page == input
            &&& simple_ran(r.4@, r.5@, #[trigger] decode(r.4@, i), r.0, r.3@)
            &&& simple_wrote(r.4@, i, decode(r.4@, i), r.0, r.3@, page, r.1 as nat)
        }
}

} // verus!
