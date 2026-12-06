// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The completion of an intercepted VMMCALL (V8c): the root's hypercall, as VMCALL is on VMX
//! (docs/abi.md, "Calling convention"). VMMCALL performs no CPL check, and its intercept takes
//! priority over its exceptions (APM Vol. 2 §15.18, Table 15-7), so it exits from any CPL, as
//! VMCALL does on VMX, and hv's dispatcher raises #UD for a call from above CPL 0. A VMMCALL with
//! LOCK never reaches it: the exit layer raises the #UD first.

#[cfg(verus_keep_ghost)]
use hv_virt::block::ControlBlock;
use hv_virt::exit::Exit;
use vstd::prelude::*;

use super::Handled;
#[cfg(verus_keep_ghost)]
use super::spec::handled;
use crate::block::Block;

verus! {

/// Reports an intercepted VMMCALL, which the guest's code gave `len` bytes: the interface's
/// hypercall exit, whose dispatcher checks the CPL, as VMX's does for VMCALL, and completes the
/// call.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub fn complete(block: &mut Block, len: u8) -> (h: Handled)
    requires
        old(block).guest().injection is None,
    ensures
        handled(*old(block), *final(block), h),
        h == Handled::Exit(Exit::Hypercall),
{
    Handled::Exit(Exit::Hypercall)
}

} // verus!
