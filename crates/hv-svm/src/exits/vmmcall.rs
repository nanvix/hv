// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The completion of an intercepted VMMCALL (V8c): the root's hypercall, as VMCALL is on VMX.

#[cfg(verus_keep_ghost)]
use hv_virt::block::ControlBlock;
use hv_virt::exit::Exit;
use vstd::prelude::*;

use super::Handled;
#[cfg(verus_keep_ghost)]
use super::spec::handled;
use crate::block::Block;

verus! {

/// Completes or reports an intercepted VMMCALL, which the guest's code gave `len` bytes: the
/// interface's hypercall exit, whose dispatcher checks the CPL, as VMX's does for VMCALL.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub fn complete(block: &mut Block, len: u8) -> (h: Handled)
    requires
        old(block).guest().injection is None,
    ensures
        handled(*old(block), *final(block), h),
{
    Handled::Exit(Exit::Hypercall)
}

} // verus!
