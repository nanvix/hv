// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! SVM on the processor that runs this code (§15.4), through hv-intrinsics' trusted wrappers:
//! reading what capability discovery needs, and enabling SVM, with EFER.SVME and the processor's
//! host save area, where VMRUN saves hv's state and #VMEXIT restores it from (§15.30.4).

use hv_intrinsics::cpu::cpuid;
use hv_intrinsics::msr;
use vstd::prelude::*;

use crate::caps::{Caps, Missing, Raw, discover};

verus! {

/// The MSRs that hv reads or writes here (APM Vol. 2 Appendix A).
const EFER: u32 = 0xc000_0080;

const SYSCFG: u32 = 0xc001_0010;

const VM_CR: u32 = 0xc001_0114;

const VM_HSAVE_PA: u32 = 0xc001_0117;

/// EFER.SVME (bit 12), which enables the SVM instructions (§15.4).
const SVME: u64 = 0x1000;

/// Why a processor can't run guests under SVM.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unusable {
    /// It lacks what hv needs from SVM.
    Missing(Missing),
    /// VM_HSAVE_PA wouldn't take the host save area's address: it isn't 4-KByte aligned, or it lies
    /// at or above the maximum physical address (§15.30.4).
    HostSave,
}

/// A host save area: a 4-KByte frame that only the processor reads and writes, in a format of its
/// own, once VM_HSAVE_PA points at it.
#[repr(C, align(4096))]
pub struct HostSave(pub [u8; 4096]);

/// A processor with SVM enabled: its capabilities, and the physical address of its host save area.
pub struct Cpu {
    pub(crate) caps: Caps,
    pub(crate) hsave: u64,
}

impl Cpu {
    /// The processor's SVM capabilities, in specifications.
    pub closed spec fn spec_caps(&self) -> Caps {
        self.caps
    }

    /// The physical address of the processor's host save area, in specifications.
    pub closed spec fn spec_hsave(&self) -> u64 {
        self.hsave
    }

    /// The processor's SVM capabilities.
    pub fn caps(&self) -> (caps: &Caps)
        ensures
            *caps == self.spec_caps(),
    {
        &self.caps
    }

    /// The physical address of the processor's host save area.
    pub fn hsave(&self) -> (pa: u64)
        ensures
            pa == self.spec_hsave(),
    {
        self.hsave
    }
}

/// The value of MSR `msr` if `exists`, and 0 otherwise.
///
/// # Safety
///
/// If `exists`, the MSR exists and reads without side effects.
unsafe fn read_msr_if(exists: bool, msr: u32) -> u64 {
    if exists {
        // SAFETY: the caller guarantees that the MSR exists and that reading it is harmless.
        unsafe { msr::read(msr) }
    } else {
        0
    }
}

/// The EAX, EBX, ECX, and EDX that CPUID returns for `leaf` and `subleaf`, if the processor's
/// maximum leaf of its range is at least `leaf`, and 0 otherwise.
fn leaf(leaf: u32, subleaf: u32, max: u32) -> (u32, u32, u32, u32) {
    if leaf <= max {
        let r = cpuid(leaf, subleaf);
        (r.eax, r.ebx, r.ecx, r.edx)
    } else {
        (0, 0, 0, 0)
    }
}

/// Reads what capability discovery needs on this processor: each CPUID leaf only up to the
/// processor's maximum, and each MSR only where CPUID enumerates it.
pub fn read_raw() -> Raw {
    let max_leaf = cpuid(0, 0).eax;
    let max_extended = cpuid(0x8000_0000, 0).eax;
    let (_, _, cpuid_1_ecx, _) = leaf(1, 0, max_leaf);
    let (_, cpuid_7_ebx, cpuid_7_ecx, _) = leaf(7, 0, max_leaf);
    let (cpuid_d_1_eax, _, _, _) = leaf(0xd, 1, max_leaf);
    let (_, _, cpuid_80000001_ecx, cpuid_80000001_edx) = leaf(0x8000_0001, 0, max_extended);
    let (cpuid_80000008_eax, cpuid_80000008_ebx, _, _) = leaf(0x8000_0008, 0, max_extended);
    let (cpuid_8000000a_eax, cpuid_8000000a_ebx, _, cpuid_8000000a_edx) = leaf(
        0x8000_000a,
        0,
        max_extended,
    );
    let (sme, cpuid_8000001f_ebx, _, _) = leaf(0x8000_001f, 0, max_extended);
    let (cpuid_80000021_eax, _, _, _) = leaf(0x8000_0021, 0, max_extended);
    // SAFETY: SYSCFG exists where CPUID enumerates SME (Fn8000_001F_EAX[0]), and VM_CR where it
    // enumerates SVM (§15.30.1), and both read without side effects.
    let (syscfg, vm_cr) = unsafe {
        (read_msr_if(sme & 1 != 0, SYSCFG), read_msr_if(cpuid_80000001_ecx & 4 != 0, VM_CR))
    };
    Raw {
        cpuid_1_ecx,
        cpuid_7_ebx,
        cpuid_7_ecx,
        cpuid_d_1_eax,
        cpuid_80000001_ecx,
        cpuid_80000001_edx,
        cpuid_80000008_eax,
        cpuid_80000008_ebx,
        cpuid_8000000a_eax,
        cpuid_8000000a_ebx,
        cpuid_8000000a_edx,
        cpuid_8000001f_ebx,
        cpuid_80000021_eax,
        syscfg,
        vm_cr,
    }
}

/// Enables SVM on this processor, with its host save area at physical address `hsave`: discovers
/// its capabilities, sets EFER.SVME, keeping EFER's other bits, and points VM_HSAVE_PA at the
/// area, which VM_HSAVE_PA takes (`svm::enable::hsave_pa_ok`).
///
/// # Safety
///
/// The processor runs at CPL 0 in 64-bit mode, and `hsave` is the physical address of a host save
/// area that only this processor uses, from now on.
pub unsafe fn enable(hsave: u64) -> (r: Result<Cpu, Unusable>)
    ensures
        r matches Ok(cpu) ==> cpu.spec_hsave() == hsave && hv_hwspec::svm::enable::hsave_pa_ok(
            cpu.spec_caps()@,
            hsave,
        ),
{
    let facts = read_raw();
    let caps = match discover(&facts) {
        Ok(caps) => caps,
        Err(missing) => return Err(Unusable::Missing(missing)),
    };
    if hsave & 0xfff != 0 || hsave >> caps.svm().phys_width != 0 {
        Err(Unusable::HostSave)
    } else {
        // SAFETY: EFER exists on every processor with long mode. Discovery found SVMDIS clear and
        // SVM enumerated, so the write takes SVME (`svm::enable::svme_settable`), which enables the
        // SVM instructions and changes none of hv's running state; the other bits keep their
        // values.
        unsafe { msr::write(EFER, msr::read(EFER) | SVME) };
        // SAFETY: VM_HSAVE_PA exists where SVM does, and takes `hsave`, which is aligned and below
        // the maximum physical address; the caller guarantees that its frame is this processor's
        // own.
        unsafe { msr::write(VM_HSAVE_PA, hsave) };
        Ok(Cpu { caps, hsave })
    }
}

} // verus!
