// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The hypercalls that `HVCALL` makes for user space (docs/hvdrv.md, "`HVCALL`"): hv's simple calls
//! whose inputs hold no root frames, and whose effects hvdrv doesn't track.

use crate::{hv_abi::hypercall::CallCode, uapi};

/// What a call's input names first, which hvdrv checks before the call.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Names {
    /// Nothing that hvdrv checks.
    Nothing,
    /// One of the file's partitions.
    Partition,
    /// One of the file's partitions, or the root: the call only reads.
    PartitionOrRoot,
    /// One of the file's partitions, then one of its VPs, at [`VP_OFFSET`], which the call needs
    /// idle: hvdrv claims it, so that no thread runs it meanwhile.
    IdleVp,
}

/// Where the inputs that name a VP name it: after the partition.
pub(crate) const VP_OFFSET: usize = 8;

/// The calls, in `uapi::HVCALLS`' order.
const CALLS: [(CallCode, Names); 13] = [
    (CallCode::GET_PARTITION_PROPERTY, Names::PartitionOrRoot),
    (CallCode::SET_PARTITION_PROPERTY, Names::Partition),
    (CallCode::GET_VP_REGISTERS, Names::IdleVp),
    (CallCode::SET_VP_REGISTERS, Names::IdleVp),
    (CallCode::TRANSLATE_GVA, Names::IdleVp),
    // hv asserts an interrupt for a VP in any state, a running one included.
    (CallCode::ASSERT_INTERRUPT, Names::Partition),
    // As above, for the VPs that the destination names among the partition's.
    (CallCode::ASSERT_VIRTUAL_INTERRUPT, Names::Partition),
    (CallCode::GET_SUPPORTED_CPUID, Names::Nothing),
    (CallCode::SET_VP_CPUID, Names::IdleVp),
    (CallCode::SET_MSR_POLICY, Names::Partition),
    (CallCode::SET_HYPERCALL_POLICY, Names::Partition),
    (CallCode::LOG_READ, Names::Nothing),
    (CallCode::STATS, Names::PartitionOrRoot),
];

/// What the input of `code` names first, if `HVCALL` makes the call.
pub(crate) fn names(code: CallCode) -> Option<Names> {
    CALLS
        .iter()
        .find(|(call, _)| *call == code)
        .map(|&(_, names)| names)
}

// The interface lists the same calls.
const _: () = {
    assert!(CALLS.len() == uapi::HVCALLS.len());
    let mut index = 0;
    while index < CALLS.len() {
        assert!(CALLS[index].0.0 == uapi::HVCALLS[index]);
        index += 1;
    }
};
