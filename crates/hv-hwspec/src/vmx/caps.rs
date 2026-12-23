// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The capabilities of a logical processor that VM-entry checks depend on: the VMX capability
//! MSRs (SDM Vol. 3D Appendix A) and the CPUID-enumerated facts that the checks name, with the
//! checks that depend on them alone.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::memtype::*;

verus! {

/// The VMX capabilities of a logical processor that supports Intel 64 architecture, so that
/// IA32_VMX_BASIC[48] is 0 (Appendix A.1).
pub struct VmxCaps {
    /// IA32_VMX_BASIC (A.1).
    pub basic: u64,
    /// The allowed settings of the pin-based VM-execution controls: IA32_VMX_TRUE_PINBASED_CTLS
    /// if IA32_VMX_BASIC[55] is 1, and IA32_VMX_PINBASED_CTLS otherwise (A.3.1).
    pub pinbased: u64,
    /// The allowed settings of the primary processor-based VM-execution controls: the TRUE MSR
    /// as for `pinbased` (A.3.2).
    pub procbased: u64,
    /// IA32_VMX_PROCBASED_CTLS2 (A.3.3).
    pub procbased2: u64,
    /// The allowed settings of the primary VM-exit controls: the TRUE MSR as for `pinbased`
    /// (A.4.1).
    pub exit: u64,
    /// The allowed settings of the VM-entry controls: the TRUE MSR as for `pinbased` (A.5).
    pub entry: u64,
    /// IA32_VMX_MISC (A.6).
    pub misc: u64,
    /// IA32_VMX_CR0_FIXED0 and IA32_VMX_CR0_FIXED1 (A.7).
    pub cr0_fixed0: u64,
    pub cr0_fixed1: u64,
    /// IA32_VMX_CR4_FIXED0 and IA32_VMX_CR4_FIXED1 (A.8).
    pub cr4_fixed0: u64,
    pub cr4_fixed1: u64,
    /// IA32_VMX_EPT_VPID_CAP (A.10).
    pub ept_vpid_cap: u64,
    /// MAXPHYADDR as CPUID.80000008H:EAX[7:0] enumerates it.
    pub maxphyaddr: u64,
    /// IA32_TME_ACTIVATE[39:36] if TME is configured (IA32_TME_ACTIVATE[0] = 1), and 0
    /// otherwise: the physical-address bits for TDX-private key IDs, which reduce MAXPHYADDR
    /// outside SEAM (§29.2.1).
    pub tme_keyid_bits: u64,
    /// The linear-address width: CPUID.80000008H:EAX[15:8].
    pub linear_width: u64,
    /// CPUID.80000001H:EDX[20]: IA32_EFER.NXE isn't reserved.
    pub nx: bool,
    /// CPUID.(EAX=07H,ECX=01H):EAX[26]: linear-address masking, with which CR3 bits 62:61
    /// aren't reserved.
    pub lam: bool,
    /// CPUID.(EAX=07H,ECX=0):EBX[2]: SGX.
    pub sgx: bool,
    /// CPUID.(EAX=07H,ECX=0):EBX[11]: RTM.
    pub rtm: bool,
    /// The IA32_DEBUGCTL bits that the processor supports; the other bits are reserved, and
    /// which ones they are is model-specific (SDM Vol. 3B §20.4.1).
    pub debugctl_supported: u64,
}

/// Whether control vector `value` has a setting that capability MSR `msr` allows: bits 31:0 of
/// the MSR are the controls that must be 1, and bits 63:32 the controls that may be 1 (A.3.1,
/// A.3.2, A.3.3, A.4.1, A.5).
pub open spec fn allowed_settings(msr: u64, value: u32) -> bool {
    let v = value as u64;
    msr & 0xffff_ffff & !v == 0 && v & !(msr >> 32) == 0
}

/// MAXPHYADDR outside SEAM: the CPUID value less the key-ID bits that TDX reserves (§29.2.1).
pub open spec fn phys_width(caps: VmxCaps) -> u64 {
    (caps.maxphyaddr - caps.tme_keyid_bits) as u64
}

/// Whether `addr` sets no bit at or above MAXPHYADDR outside SEAM, as physical addresses in the
/// VMCS must not (§29.2.1).
pub open spec fn phys_addr_ok(caps: VmxCaps, addr: u64) -> bool {
    addr >> phys_width(caps) == 0
}

/// Whether `addr` is canonical: bits 63:N-1 are identical, where N is the linear-address width
/// (SDM Vol. 3A §4.5).
pub open spec fn canonical(caps: VmxCaps, addr: u64) -> bool {
    let high = addr >> (caps.linear_width - 1) as u64;
    high == 0 || high == u64::MAX >> (caps.linear_width - 1) as u64
}

/// Whether `cr0` has the values that IA32_VMX_CR0_FIXED0 and IA32_VMX_CR0_FIXED1 fix in VMX
/// operation, except in the bits of `unchecked` (A.7).
pub open spec fn cr0_fixed_ok(caps: VmxCaps, cr0: u64, unchecked: u64) -> bool {
    caps.cr0_fixed0 & !cr0 & !unchecked == 0 && cr0 & !caps.cr0_fixed1 & !unchecked == 0
}

/// Whether `cr4` has the values that IA32_VMX_CR4_FIXED0 and IA32_VMX_CR4_FIXED1 fix in VMX
/// operation (A.8).
pub open spec fn cr4_fixed_ok(caps: VmxCaps, cr4: u64) -> bool {
    caps.cr4_fixed0 & !cr4 == 0 && cr4 & !caps.cr4_fixed1 == 0
}

/// Whether `cr3` sets no reserved bit for physical-address width `width`: bits 63:width,
/// except bits 62:61 with linear-address masking (SDM Vol. 3A §2.5, §5.5.1; §29.2.2,
/// §29.3.1.1).
pub open spec fn cr3_ok(caps: VmxCaps, cr3: u64, width: u64) -> bool {
    let lam_bits = if caps.lam {
        mask(62, 61)
    } else {
        0
    };
    (cr3 & !lam_bits) >> width == 0
}

/// Whether `efer` sets no reserved bit of IA32_EFER: only SCE (bit 0), LME (bit 8), LMA
/// (bit 10), and, with execute-disable support, NXE (bit 11) are defined (SDM Vol. 3A §2.2.1).
pub open spec fn efer_ok(caps: VmxCaps, efer: u64) -> bool {
    let defined = 0x501u64 | if caps.nx {
        0x800u64
    } else {
        0
    };
    efer & !defined == 0
}

/// Whether WRMSR could write `pat` to IA32_PAT at CPL 0: each byte is 0 (UC), 1 (WC), 4 (WT),
/// 5 (WP), 6 (WB), or 7 (UC-) (§29.2.2, §29.3.1.1).
pub open spec fn pat_ok(pat: u64) -> bool {
    forall|i: u64| i < 8 ==> #[trigger] pat_memory_type(pat, i) is Some
}

} // verus!
