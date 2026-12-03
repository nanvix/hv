// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::hypercall::{Status, status as code};
use hv_spec::hypercall::memory::in_large;
use hv_spec::hypercall::partition::{has_room, in_setup};
use hv_spec::hypercall::{Call, Rep};
use hv_spec::prim::LARGE_PAGE_FRAMES;
use hv_spec::state::State;
use vstd::prelude::*;

use crate::partition::spec::{map_refused, root_ram};
use crate::partition::{Error, Reason, TSC_OFFSET};

verus! {

/// The ABI status of failure `e`: the status of the precondition that failed, or a lack of hv
/// memory.
pub open spec fn status(e: Error) -> Status {
    match e {
        Error::Invalid(Reason::Partition) => code::INVALID_PARTITION_ID,
        Error::Invalid(Reason::State) => code::INVALID_PARTITION_STATE,
        Error::Invalid(Reason::Property) => code::UNKNOWN_PROPERTY,
        Error::Invalid(Reason::Parameter) => code::INVALID_PARAMETER,
        Error::Invalid(Reason::InUse) => code::OBJECT_IN_USE,
        Error::Invalid(Reason::Access) => code::ACCESS_DENIED,
        Error::Invalid(Reason::NoResources) => code::NO_RESOURCES,
        Error::Invalid(Reason::VpIndex) => code::INVALID_VP_INDEX,
        Error::Invalid(Reason::VpState) => code::INVALID_VP_STATE,
        Error::Invalid(Reason::RegisterValue) => code::INVALID_REGISTER_VALUE,
        Error::Invalid(Reason::Cpuid) => code::CPUID_FEATURE_VALIDATION_ERROR,
        Error::Invalid(Reason::CpuidXsave) => code::CPUID_XSAVE_FEATURE_VALIDATION_ERROR,
        Error::InsufficientMemory => code::INSUFFICIENT_MEMORY,
    }
}

/// What `reason` says about `s` when the table refuses partition call `call`.
pub open spec fn refused(s: State, call: Call, reason: Reason) -> bool {
    match call {
        Call::CreatePartition => reason == Reason::NoResources && !has_room(s),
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
        Call::SetProperty { partition, prop, value: _ } => match reason {
            Reason::Partition => !s.is_child(partition),
            Reason::State => s.is_child(partition) && s.partitions[partition].phase is Finalized,
            Reason::Property => in_setup(s, partition) && prop != TSC_OFFSET as nat,
            _ => false,
        },
        Call::FinalizePartition { partition } => match reason {
            Reason::Partition => !s.is_child(partition),
            Reason::State => s.is_child(partition) && s.partitions[partition].phase is Finalized,
            _ => false,
        },
        _ => false,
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

} // verus!
