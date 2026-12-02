// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VMX capability discovery: what the processor's VMX implementation offers (the capability MSRs,
//! SDM Vol. 3D Appendix A, and the CPUID facts that VM-entry checks depend on), and whether hv can
//! run on it.
//!
//! hv requires what its VMCSs use and treats every other feature as optional. Nested VMX under
//! QEMU/WHPX (docs/nested-probe.md) passes: it has no VMX-preemption timer, no wait-for-SIPI
//! activity state, no APIC virtualization, VMCS shadowing, PML, or WBINVD exiting, and only
//! write-back EPT paging structures, and none of these stops hv.

use hv_hwspec::vmx::caps::VmxCaps;
use vstd::prelude::*;

use crate::bits::bit;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// What discovery reads: the VMX capability MSRs, and the CPUID registers whose bits VM-entry
/// checks depend on. An MSR that the processor doesn't enumerate reads as 0 here, as does a CPUID
/// leaf above the processor's maximum.
#[derive(Clone, Copy, Debug)]
pub struct Raw {
    /// CPUID.01H:ECX, whose bit 5 enumerates VMX.
    pub cpuid_1_ecx: u32,
    /// CPUID.(EAX=07H,ECX=0):EBX, whose bit 2 enumerates SGX and bit 11 RTM.
    pub cpuid_7_ebx: u32,
    /// CPUID.(EAX=07H,ECX=1):EAX, whose bit 26 enumerates linear-address masking.
    pub cpuid_7_1_eax: u32,
    /// CPUID.80000001H:EDX, whose bit 20 enumerates execute-disable (IA32_EFER.NXE).
    pub cpuid_80000001_edx: u32,
    /// CPUID.80000008H:EAX: MAXPHYADDR in bits 7:0, and the linear-address width in bits 15:8.
    pub cpuid_80000008_eax: u32,
    /// IA32_TME_ACTIVATE, where CPUID.(EAX=07H,ECX=0):ECX[13] enumerates TME.
    pub tme_activate: u64,
    /// IA32_VMX_BASIC.
    pub basic: u64,
    /// IA32_VMX_PINBASED_CTLS, IA32_VMX_PROCBASED_CTLS, IA32_VMX_EXIT_CTLS, and
    /// IA32_VMX_ENTRY_CTLS.
    pub controls: Controls,
    /// Their TRUE variants (IA32_VMX_TRUE_PINBASED_CTLS and so on), where IA32_VMX_BASIC[55] is 1.
    pub true_controls: Controls,
    /// IA32_VMX_PROCBASED_CTLS2, where the primary controls allow "activate secondary controls".
    pub procbased2: u64,
    /// IA32_VMX_EPT_VPID_CAP, where the secondary controls allow "enable EPT" or "enable VPID".
    pub ept_vpid_cap: u64,
    /// IA32_VMX_MISC.
    pub misc: u64,
    /// IA32_VMX_CR0_FIXED0, IA32_VMX_CR0_FIXED1, IA32_VMX_CR4_FIXED0, and IA32_VMX_CR4_FIXED1.
    pub cr0_fixed0: u64,
    pub cr0_fixed1: u64,
    pub cr4_fixed0: u64,
    pub cr4_fixed1: u64,
}

/// The capability MSRs of the pin-based, primary processor-based, VM-exit, and VM-entry controls.
#[derive(Clone, Copy, Debug)]
pub struct Controls {
    pub pinbased: u64,
    pub procbased: u64,
    pub exit: u64,
    pub entry: u64,
}

/// The EPT and VPID capabilities that hv uses (A.10): a page-walk length of 4 (bit 6), write-back
/// paging structures (14), INVEPT (20) with its single-context (25) and all-context (26) types,
/// and INVVPID (32) with its single-context (41) and all-context (42) types.
pub const EPT_VPID_USED: u64 = 0x0601_0610_4040;

/// The IA32_DEBUGCTL bits that hv counts as supported: LBR (bit 0) and BTF (bit 1), which every
/// processor with VMX supports (SDM Vol. 3B §20.4.1). The real set is model-specific and may be
/// larger, so hv traps guest writes to IA32_DEBUGCTL and keeps them within these bits.
pub const DEBUGCTL_SUPPORTED: u64 = 0x3;

/// What a processor lacks that hv needs from VMX.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Missing {
    /// CPUID doesn't enumerate VMX.
    Vmx,
    /// IA32_VMX_BASIC reports VMCS regions that hv can't use: larger than a 4-KByte frame,
    /// limited to 32-bit physical addresses, or not write-back.
    Vmcs,
    /// An EPT or VPID capability in `EPT_VPID_USED`.
    EptVpid,
    /// VM exits don't save IA32_EFER.LMA in the "IA-32e mode guest" VM-entry control
    /// (IA32_VMX_MISC[5]).
    Misc,
    /// CPUID reports a linear-address width other than 48 or 57 bits, or a MAXPHYADDR above 52
    /// bits or not above the TME key-ID bits.
    AddressWidths,
}

/// The VMX capabilities of a processor that has everything hv needs (`spec::requirements_met`):
/// `discover` makes them.
pub struct Caps {
    pub(crate) vmx: VmxCaps,
}

impl Caps {
    /// The capabilities that VM-entry checks depend on.
    pub fn vmx(&self) -> (vmx: &VmxCaps)
        ensures
            *vmx == self@,
    {
        &self.vmx
    }
}

/// Fills hwspec's `VmxCaps` from `raw` (`spec::vmx_caps`).
fn vmx_caps(raw: &Raw) -> (vmx: VmxCaps)
    ensures
        vmx == spec::vmx_caps(*raw),
{
    let controls = if bit(raw.basic, 55) {
        raw.true_controls
    } else {
        raw.controls
    };
    let tme_keyid_bits = if bit(raw.tme_activate, 0) {
        (raw.tme_activate >> 36) & 0xf
    } else {
        0
    };
    let widths = raw.cpuid_80000008_eax as u64;
    VmxCaps {
        basic: raw.basic,
        pinbased: controls.pinbased,
        procbased: controls.procbased,
        procbased2: raw.procbased2,
        exit: controls.exit,
        entry: controls.entry,
        misc: raw.misc,
        cr0_fixed0: raw.cr0_fixed0,
        cr0_fixed1: raw.cr0_fixed1,
        cr4_fixed0: raw.cr4_fixed0,
        cr4_fixed1: raw.cr4_fixed1,
        ept_vpid_cap: raw.ept_vpid_cap,
        maxphyaddr: widths & 0xff,
        tme_keyid_bits,
        linear_width: (widths >> 8) & 0xff,
        nx: bit(raw.cpuid_80000001_edx as u64, 20),
        lam: bit(raw.cpuid_7_1_eax as u64, 26),
        sgx: bit(raw.cpuid_7_ebx as u64, 2),
        rtm: bit(raw.cpuid_7_ebx as u64, 11),
        debugctl_supported: DEBUGCTL_SUPPORTED,
    }
}

/// Discovers the VMX capabilities of the processor that `raw` was read on, or what it lacks that hv
/// needs.
pub fn discover(raw: &Raw) -> (r: Result<Caps, Missing>)
    ensures
        r is Ok <==> spec::supported(*raw),
        r matches Ok(caps) ==> caps@ == spec::vmx_caps(*raw),
{
    let vmx = vmx_caps(raw);
    if !bit(raw.cpuid_1_ecx as u64, 5) {
        return Err(Missing::Vmx);
    }
    if (vmx.basic >> 32) & 0x1fff > 0x1000 || bit(vmx.basic, 48) || (vmx.basic >> 50) & 0xf != 6 {
        return Err(Missing::Vmcs);
    }
    if vmx.ept_vpid_cap & EPT_VPID_USED != EPT_VPID_USED {
        return Err(Missing::EptVpid);
    }
    if !bit(vmx.misc, 5) {
        return Err(Missing::Misc);
    }
    if !(vmx.tme_keyid_bits < vmx.maxphyaddr && vmx.maxphyaddr <= 52 && (vmx.linear_width == 48
        || vmx.linear_width == 57)) {
        return Err(Missing::AddressWidths);
    }
    Ok(Caps { vmx })
}

} // verus!
