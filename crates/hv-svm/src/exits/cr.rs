// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The completion of the intercepted control-register accesses (V8b): the MOVs to and from CR0
//! and CR4 that VMX runs natively, against hv-hwspec's `svm::cr`, and the interface's CR-access
//! exit for the others (docs/architecture/svm-control-blocks.md, "Control blocks", CR0 and CR4
//! ownership).

use hv_hwspec::insn::Insn;
use hv_hwspec::svm::caps::SvmCaps;
#[cfg(verus_keep_ghost)]
use hv_virt::block::ControlBlock;
use vstd::prelude::*;

use super::Handled;
#[cfg(verus_keep_ghost)]
use super::spec::handled;
use crate::block::Block;

verus! {

/// Completes or reports an intercepted access to a control register, `insn`: a MOV to or from
/// CR0, CR4, or CR8, CLTS, LMSW from a register, or SMSW into one, which the guest's code gave
/// `len` bytes and operand size `size` (SMSW's), on a processor with capabilities `caps`. A LOCK
/// that the instruction can't take never reaches it: the exit layer raises the #UD first. For now
/// it refuses each access (V8b completes them).
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub fn complete(block: &mut Block, caps: &SvmCaps, insn: Insn, len: u8, size: u8) -> (h: Handled)
    requires
        old(block).guest().injection is None,
        insn is MovToCr || insn is MovFromCr || insn is Clts || insn is Lmsw || insn is Smsw,
    ensures
        handled(*old(block), *final(block), h),
{
    Handled::Unsupported
}

} // verus!
