// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Enabling SVM on a logical processor (APM Vol. 2 §15.4): EFER.SVME enables the SVM
//! instructions, the VM_CR MSR's SVMDIS bit decides whether a WRMSR can set it (§15.30.1), and the
//! VM_HSAVE_PA MSR holds the physical address of the host save area that VMRUN and #VMEXIT use
//! (§15.30.4).

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::svm::caps::*;

verus! {

/// The index of the VM_CR MSR (§15.30.1).
pub open spec const VM_CR: u32 = 0xc001_0114;

/// The index of the VM_HSAVE_PA MSR (§15.30.4).
pub open spec const VM_HSAVE_PA: u32 = 0xc001_0117;

/// EFER.SVME, bit 12: the SVM instructions VMRUN, VMLOAD, VMSAVE, CLGI, VMMCALL, and INVLPGA raise
/// #UD unless it's set (§3.1.7, §15.4).
pub open spec const EFER_SVME: u64 = 0x1000;

/// VM_CR.LOCK, bit 3: while it's set, writes to LOCK and SVMDIS are silently ignored (§15.30.1).
pub open spec fn vm_cr_lock(vm_cr: u64) -> bool {
    bit(vm_cr, 3)
}

/// VM_CR.SVMDIS, bit 4: while it's set, writes to EFER treat SVME as a bit that must be zero
/// (§15.30.1).
pub open spec fn vm_cr_svmdis(vm_cr: u64) -> bool {
    bit(vm_cr, 4)
}

/// Whether a WRMSR to EFER can set SVME on a processor whose VM_CR is `vm_cr`: SVMDIS is clear,
/// and SVME is among the EFER bits that the processor supports (§3.1.7, §15.30.1).
pub open spec fn svme_settable(caps: SvmCaps, vm_cr: u64) -> bool {
    &&& !vm_cr_svmdis(vm_cr)
    &&& caps.efer_supported & EFER_SVME != 0
}

/// Whether a WRMSR to VM_HSAVE_PA can write `pa` without raising #GP: its low 12 bits are zero,
/// and it's below the maximum supported physical address (§15.30.4).
pub open spec fn hsave_pa_ok(caps: SvmCaps, pa: u64) -> bool {
    &&& pa & 0xfff == 0
    &&& phys_addr_ok(caps, pa)
}

} // verus!
