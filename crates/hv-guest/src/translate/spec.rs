// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What translation's outcome must be.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::bits::bit;
use hv_hwspec::linear::{self, LinearResult, PagingKind};
use hv_hwspec::pae::PaeMode;
use hv_hwspec::paging::{self, WalkResult};
use hv_hwspec::paging32::Paging32Mode;
use vstd::prelude::*;

use super::*;
use crate::translation::spec::walk_matches;

verus! {

/// Whether translating `la` in the paging mode that `regs` select reads an entry in the 8-byte
/// word at `gpa`.
pub open spec fn linear_reads(
    mem: PhysMem,
    features: linear::Features,
    regs: linear::LinearRegs,
    la: u64,
    gpa: u64,
) -> bool {
    match linear::paging_kind(regs) {
        PagingKind::Off => false,
        PagingKind::Bits32 => {
            let mode = Paging32Mode {
                pse: bit(regs.cr4, 4),
                pse36: features.pse36,
                maxphyaddr: features.maxphyaddr,
            };
            crate::paging32::spec::walk_reads(mem, mode, regs.cr3, la, gpa)
        },
        PagingKind::Pae => {
            let mode = PaeMode { nxe: bit(regs.efer, 11), maxphyaddr: features.maxphyaddr };
            crate::pae::spec::walk_reads(mem, mode, regs.pdptes, la, gpa)
        },
        _ => crate::ia32e::spec::walk_reads(
            mem,
            linear::paging_mode(features, regs),
            regs.cr3,
            la,
            gpa,
        ),
    }
}

/// Whether `r`, the outcome of translating through `mem`, is `l`, the model's outcome, or a
/// failure to read an entry that `mem` can't read.
pub open spec fn walk_matches_linear<M: GpaReader>(
    mem: &M,
    r: Result<Mapping, Fault>,
    l: LinearResult,
) -> bool {
    match r {
        Ok(Mapping::Unpaged(gpa)) => l == LinearResult::Unpaged(gpa),
        Ok(Mapping::Paged(t)) => l matches LinearResult::Paged(w) && walk_matches(mem, Ok(t), w),
        Err(fault) => l matches LinearResult::Paged(w) && walk_matches(mem, Err(fault), w),
    }
}

/// The outcome that the model gives for access `a` through `la`: the guest-physical address, or
/// the fault.
pub open spec fn model_access(
    mem: PhysMem,
    features: linear::Features,
    regs: linear::LinearRegs,
    la: u64,
    a: paging::Access,
) -> Result<u64, Fault> {
    match linear::translate(mem, features, regs, la) {
        LinearResult::Unpaged(gpa) => Ok(gpa),
        LinearResult::Paged(WalkResult::Translated(t)) => if linear::access_permitted(
            features,
            regs,
            t,
            a,
        ) {
            Ok(paging::phys_addr(t, la))
        } else {
            Err(Fault::Denied)
        },
        LinearResult::Paged(WalkResult::NotPresent) => Err(Fault::NotPresent),
        LinearResult::Paged(WalkResult::ReservedBit) => Err(Fault::ReservedBit),
        LinearResult::Paged(WalkResult::NonCanonical) => Err(Fault::NonCanonical),
    }
}

/// Whether `r`, the outcome of an access's translation through `mem`, is the model's outcome, or
/// a failure to read an entry that `mem` can't read.
pub open spec fn access_matches<M: GpaReader>(
    mem: &M,
    r: Result<u64, Fault>,
    model: Result<u64, Fault>,
) -> bool {
    match r {
        Err(Fault::Unreadable(gpa)) => !mem.readable(gpa),
        _ => r == model,
    }
}

} // verus!
