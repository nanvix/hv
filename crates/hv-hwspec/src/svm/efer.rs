// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A WRMSR to EFER (C000_0080h) at CPL 0 (APM Vol. 2 §3.1.7, §14.6.2, §15.16): which writes
//! fault, what a write that doesn't fault leaves in EFER, and which changes to a guest's EFER in
//! its VMCB oblige the VMM to flush the guest's translations. A VMM that intercepts a guest's
//! accesses to EFER, as hv's SVM backend does to keep SVME its own, completes the guest's WRMSR in
//! its stead with them. RDMSR and WRMSR raise #GP above CPL 0 before their intercepts (§15.11: the
//! exceptions common to all MSRs come first, then the permission map's intercepts, then the MSR's
//! own exceptions; `intercepts::privilege_may_exit`), so only executions at CPL 0 exit, and a VMM
//! that completes them applies EFER's own checks. A WRMSR's value is EDX:EAX.
//!
//! The predicates take the EFER bits whose features the processor supports (`supported`,
//! `caps::SvmCaps::efer_supported`), which a VMM may narrow to the features that it gives a guest:
//! a write that sets the enable bit of any other feature faults, as it would on a processor
//! without that feature.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::svm::caps::efer_reserved;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The index of EFER (§3.1.7).
pub open spec const EFER: u32 = 0xc000_0080;

/// EFER.LME, bit 8: long mode enable (§3.1.7).
pub open spec const EFER_LME: u64 = 0x100;

/// EFER.LMA, bit 10: long mode active, which the processor sets when software enables paging with
/// LME set (§3.1.7).
pub open spec const EFER_LMA: u64 = 0x400;

/// EFER.NXE, bit 11: no-execute enable (§3.1.7).
pub open spec const EFER_NXE: u64 = 0x800;

/// EFER's bits 7:1, which read as zero whatever a WRMSR writes there (RAZ, §3.1.7, Figure 3-9),
/// so writing them doesn't fault.
pub open spec const EFER_RAZ: u64 = 0xfe;

/// Whether a WRMSR of `value` to EFER, which holds `efer`, faults (#GP(0)) on a processor whose
/// CR0 is `cr0` and that supports the features of EFER's bits `supported` (§3.1.7, §14.6.2's Table
/// 14-5). It faults when it would:
/// - set a bit that must be zero (MBZ: 63:25, 23:22, 19, 16, and 9, `caps::efer_reserved` but bits
///   7:1), whatever `supported` says;
/// - set another bit outside `supported` but bits 7:1, which read as zero: the enable bit of a
///   feature that the processor doesn't support ("Attempting to set an enable bit for a feature
///   that is not supported by the processor will result in a #GP(0) exception"), such as LMSLE
///   where Fn8000_0008_EBX[EferLmlseUnsupported] (bit 20) is set ("attempting to set EFER.LMSLE =1
///   causes a #GP exception"), or SVME where VM_CR.SVMDIS is set (`enable::svme_settable`), which
///   `supported` leaves out there;
/// - change LMA ("When writing the EFER register the value of this bit must be preserved. [...] An
///   attempt to write a value that differs from the state determined by hardware results in a #GP
///   fault");
/// - change LME while CR0.PG (bit 31) is 1 (Table 14-5: "EFER.LME 0 → 1: If (CR0.PG=1) then
///   #GP(0); 1 → 0: If (CR0.PG=1) then #GP(0)").
pub open spec fn efer_write_faults(supported: u64, cr0: u64, efer: u64, value: u64) -> bool {
    ||| value & !((supported & !efer_reserved()) | EFER_RAZ) != 0
    ||| value & EFER_LMA != efer & EFER_LMA
    ||| value & EFER_LME != efer & EFER_LME && bit(cr0, 31)
}

/// What EFER holds after a WRMSR of `value` that doesn't fault: `value`, with bits 7:1 reading as
/// zero (Figure 3-9). Its LMA is the processor's, since a write that changes LMA faults.
pub open spec fn efer_after_write(value: u64) -> u64 {
    value & !EFER_RAZ
}

/// Whether a VMM that changes a guest's EFER from `efer` to `new` in its VMCB must flush the
/// guest's TLB entries: VMRUN and #VMEXIT write EFER without flushing, and §15.16's software rule
/// names EFER's NXE, LMA, and LME among the paging-mode state whose change in the VMCB obliges the
/// VMM to.
pub open spec fn efer_must_flush(efer: u64, new: u64) -> bool {
    (efer ^ new) & (EFER_NXE | EFER_LMA | EFER_LME) != 0
}

} // verus!
