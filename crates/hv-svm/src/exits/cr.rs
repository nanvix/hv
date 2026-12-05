// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The completion of the intercepted control-register accesses (V8b; docs/architecture/
//! svm-control-blocks.md, "Control blocks", CR0 and CR4 ownership). SVM has no read shadows or
//! guest/host masks, so a block that owns bits of CR0 or CR4 intercepts the register's writes, and
//! its reads while an owned bit's shadow differs from the register. hv completes, itself, exactly
//! the accesses that hv-virt's interface says don't exit (`spec::write_exits`, `lmsw_exits`, and
//! `clts_exits`): reads, which see the shadow's bits where hv owns them, and writes that leave
//! every owned bit as its shadow has it. Every other access to CR0 or CR4, and every access to
//! another control register, is the interface's CR-access exit (`proofs::lemma_exits`).
//!
//! A completed write does what the processor would have done, by hv-hwspec's model of a guest's
//! CR0 and CR4 writes under SVM (`svm::cr`), against the VMCB's registers, which the processor
//! checked before the intercept (APM Vol. 2 Table 15-7). hv refuses a write whose outcome the APM
//! leaves open, or on which the processor should already have faulted, and one whose register
//! value, with hv's bits in it, the model wouldn't take either (`spec::access`). CR0 takes ET,
//! EFER.LMA follows PG under LME, and the VP gets a fresh ASID where the write would flush its TLB
//! natively, or where §15.16 makes a VMM that changes the register flush; LMSW and CLTS never need
//! one (`proofs::lemma_low_cr0_writes`). No access reads the PDPTEs: under SVM, the processor
//! checks them as it translates.

use hv_hwspec::insn::Insn;
use hv_hwspec::svm::caps::SvmCaps;
#[cfg(verus_keep_ghost)]
use hv_virt::block::ControlBlock;
use hv_virt::exit::Exit;
use vstd::prelude::*;

use super::Handled;
#[cfg(verus_keep_ghost)]
use super::spec::handled;
use crate::block::Block;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// Completes or reports an intercepted access to a control register, `insn`: a MOV to or from
/// CR0, CR4, or CR8, CLTS, LMSW from a register, or SMSW into one, which the guest's code gave
/// `len` bytes and operand size `size` (SMSW's), on a processor with capabilities `caps`. A LOCK
/// that the instruction can't take never reaches it: the exit layer raises the #UD first. For now
/// it refuses each access (V8b's hook completes them, as `spec::access` says).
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

/// The VMCB's registers that completing an access to CR0 or CR4 reads.
#[derive(Clone, Copy, Debug)]
pub struct Regs {
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub efer: u64,
    /// CS.L.
    pub cs_l: bool,
    /// Whether TR holds a 16-bit TSS (type 1 or 3).
    pub tr_16bit: bool,
}

/// What hv does with a guest's intercepted access to a control register (`spec::access`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    /// The access exits to hv's handlers, as the interface's CR access, with the guest's state as
    /// it was.
    Exit(Exit),
    /// hv completes a read: general register `gpr` gets `value`.
    Read { gpr: u8, value: u64 },
    /// hv completes a write: the VMCB's CR0, CR4, and EFER after it, and whether the VP needs a
    /// fresh ASID.
    Write { cr0: u64, cr4: u64, efer: u64, flush: bool },
    /// hv refuses the access, as unsupported.
    Refused,
}

} // verus!
