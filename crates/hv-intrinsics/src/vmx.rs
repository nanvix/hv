// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VMX instructions (SDM Vol. 3C Chapter 33): entering and leaving VMX operation, managing
//! VMCSs, entering guests, and invalidating the translations that processors cache for them.
//!
//! VMX instructions report failure in RFLAGS (§33.2): CF for VMfailInvalid, when there's no current
//! VMCS to hold an error number, and ZF for VMfailValid, whose error number is in the current
//! VMCS's VM-instruction error field. An instruction executed outside VMX operation, or with
//! operands that it rejects outright, raises #UD or #GP instead, which hv treats as fatal.
//!
//! The wrappers are in [`crate::hardware`], with every other privileged instruction's and the
//! model of what each one does. They take the hardware's token, which `hardware::machine` keeps
//! in an atomic invariant: hv executes them through its `Core`s and `Handle`, which keep T1 at
//! each one. Only the files that docs/TRUSTED.md lists may use `vmptrld`, `vmwrite`, `vmlaunch`,
//! and `vmresume` ("Restricted names").

use vstd::prelude::*;

pub use crate::hardware::exit_rip;
pub use crate::hardware::legacy::{invept, invvpid, vmclear, vmread, vmxoff, vmxon};

verus! {

/// How a VMX instruction failed (§33.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VmFail {
    /// VMfailInvalid (CF = 1): there's no current VMCS, or the operand isn't a valid region.
    Invalid,
    /// VMfailValid (ZF = 1): the current VMCS's VM-instruction error field holds the reason.
    Valid,
}

/// What a VM entry that didn't fail did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Entry {
    /// The guest ran until its next VM exit.
    Exited,
    /// The gate wasn't 0, so hv didn't enter the guest.
    Gated,
}

/// A guest's general-purpose registers by number: RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, and R8
/// to R15. VM entries load them from here and VM exits save them here, except RSP, which the VMCS
/// holds.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Gprs {
    pub regs: [u64; 16],
}

/// What `vmlaunch` and `vmresume` do around a guest's run beside switching its general-purpose
/// registers: the mitigations of speculative-execution attacks across VM entries and exits that hv
/// chose for the processor and the guest.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Switch {
    /// The guest's IA32_SPEC_CTRL, with `spec_ctrl`: the entry loads it unless it's hv's, and the
    /// exit saves the guest's value here.
    pub guest_spec_ctrl: u64,
    /// hv's IA32_SPEC_CTRL, with `spec_ctrl`, which the processor holds whenever hv runs: the exit
    /// loads it, and so do the paths that don't enter.
    pub host_spec_ctrl: u64,
    /// The outer and inner loop counts of the BHB-clearing sequence, with `clear_bhb`: 5 and 5 for
    /// Intel's short sequence, and 12 and 7 for its long one.
    pub bhb_outer: u32,
    pub bhb_inner: u32,
    /// The selector that VERW checks, with `verw`. Any works, and a writable data segment's is the
    /// fastest.
    pub verw_selector: u16,
    /// Switch IA32_SPEC_CTRL between the guest's value and hv's.
    pub spec_ctrl: bool,
    /// Before the entry, write back and invalidate the L1 data cache (IA32_FLUSH_CMD).
    pub flush_l1d: bool,
    /// Last before the entry, overwrite the processor's buffers (VERW with a memory operand).
    pub verw: bool,
    /// After the exit, fill the return stack buffer with 32 entries that lead to speculation
    /// barriers.
    pub fill_rsb: bool,
    /// After the exit, overwrite the branch history.
    pub clear_bhb: bool,
}

/// The INVEPT types (§33.3 INVEPT).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InveptType {
    /// The translations derived from one EPT root, which the EPT pointer names.
    SingleContext,
    /// The translations derived from every EPT root.
    AllContext,
}

/// The INVVPID types (§33.3 INVVPID).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvvpidType {
    /// The translations of one linear address under one VPID.
    IndividualAddress,
    /// The translations under one VPID.
    SingleContext,
    /// The translations under every VPID but 0.
    AllContext,
    /// The translations under one VPID, except global ones.
    SingleContextRetainingGlobals,
}

/// Whether a VMREAD of the field with encoding `field` gave `value`. Only `vmread` shows it, so a
/// caller that promises it of a value can't make the value up, or read it from another field. It
/// says nothing about what the VMCS holds. True, and closed: `vmread` assumes nothing about the
/// value, and a proof can't use this.
pub closed spec fn gave(field: u32, value: u64) -> bool {
    true
}

/// Whether a VMWRITE wrote `value` to the field with encoding `field`. Only `hardware::vmwrite`
/// shows it, so a caller that promises it has made that write. It says nothing about what the VMCS
/// holds. True, and closed, like `gave`: `hardware::vmwrite` assumes nothing about the VMCS, and a
/// proof can't use this.
pub closed spec fn wrote(field: u32, value: u64) -> bool {
    true
}

/// Whether an INVEPT of type `kind`, with EPT pointer `eptp`, succeeded. Only `invept` shows it, so a
/// caller that promises it has executed one. It says nothing about what the processor caches. True,
/// and closed, like `gave`: `invept` assumes nothing about the TLBs, and a proof can't use this.
pub closed spec fn invept_ran(kind: InveptType, eptp: u64) -> bool {
    true
}

/// Whether an INVVPID of type `kind`, with `vpid` and linear address `addr`, succeeded, as
/// `invept_ran` says of INVEPT: only `invvpid` shows it, true, and closed.
pub closed spec fn invvpid_ran(kind: InvvpidType, vpid: u16, addr: u64) -> bool {
    true
}

} // verus!
