// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The completion of the intercepted MSR accesses (V8c): the interface's MSR exit, and IA32_EFER's
//! accesses that the policy lets run natively, which the backend completes itself, since it always
//! intercepts IA32_EFER to keep EFER.SVME set (docs/architecture/svm-control-blocks.md, "Control
//! blocks", EFER.SVME and the intercept filter).

#[cfg(verus_keep_ghost)]
use hv_virt::block::ControlBlock;
use hv_virt::exit::Exit;
use vstd::prelude::*;

use super::Handled;
#[cfg(verus_keep_ghost)]
use super::spec::handled;
use crate::block::Block;

verus! {

/// Completes or reports an intercepted RDMSR, or a WRMSR if `write`, of MSR `msr`, which the
/// guest's code gave `len` bytes. For now it reports the interface's MSR exit for each (V8c
/// completes IA32_EFER's).
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub fn complete(block: &mut Block, msr: u32, write: bool, len: u8) -> (h: Handled)
    requires
        old(block).guest().injection is None,
    ensures
        handled(*old(block), *final(block), h),
{
    Handled::Exit(Exit::Msr { msr, write })
}

} // verus!
