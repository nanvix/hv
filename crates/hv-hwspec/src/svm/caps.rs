// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The SVM capabilities of a logical processor that the SVM models check against: what CPUID
//! Fn8000_000A enumerates of SVM (APM Vol. 3 §E.4.9), long mode (Fn8000_0001_EDX, §E.4.2), the
//! address widths of Fn8000_0008_EAX (§E.4.7), and the CR4 and EFER bits that the processor
//! supports, with the checks that depend on them alone.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The SVM capabilities of a logical processor that supports SVM, as CPUID
/// Fn8000_0001_ECX[SVM] (bit 2) enumerates, so that Fn8000_000A isn't reserved (§E.4.9).
pub struct SvmCaps {
    /// Fn8000_000A_EAX[7:0], SvmRev: the SVM revision number.
    pub revision: u8,
    /// Fn8000_000A_EBX, NASID: the number of address space identifiers (ASIDs) that the processor
    /// supports (APM Vol. 2 §15.5.1).
    pub nasid: u32,
    /// Fn8000_000A_EDX: the optional SVM features that the processor supports.
    pub features: u32,
    /// Fn8000_0001_EDX[LM] (bit 29): long mode.
    pub long_mode: bool,
    /// The maximum supported physical address size in bits: Fn8000_0008_EAX[7:0], PhysAddrSize, on
    /// a processor with memory encryption off, which may take some of the bits when it's on
    /// (Fn8000_001F_EBX[11:6], PhysAddrReduction; APM Vol. 2 §7.10). hv supplies it, and may
    /// supply less.
    pub phys_width: u64,
    /// Fn8000_0008_EAX[15:8], LinAddrSize: the maximum linear address size in bits, at which
    /// `canonical` checks addresses. The APM doesn't say whether the processor checks them at
    /// LinAddrSize when CR4.LA57 is clear; the model reads it so, the most significant implemented
    /// bit being LinAddrSize - 1 (§1.1.3, §5.3.1). A caller that supplies 48 for a guest without
    /// LA57 makes `canonical` hold under either reading.
    pub linear_width: u64,
    /// The maximum guest physical address size in bits of guests that use nested paging:
    /// Fn8000_0008_EAX[23:16], GuestPhysAddrSize, or PhysAddrSize if that field is 0. No model
    /// takes it for a limit of the processor's (`svm::guest_paging`'s reading).
    pub guest_phys_width: u64,
    /// The CR4 bits whose features the processor supports (APM Vol. 2 §3.1.3). CPUID enumerates
    /// each feature but PCE's. hv supplies them, and may supply fewer.
    pub cr4_supported: u64,
    /// The EFER bits whose features the processor supports: a WRMSR that sets the enable bit of a
    /// feature that the processor doesn't support raises #GP(0) (APM Vol. 2 §3.1.7). hv supplies
    /// them, and may supply fewer.
    pub efer_supported: u64,
}

/// Fn8000_000A_EDX[NP] (bit 0): nested paging (APM Vol. 2 §15.25).
pub open spec fn np(caps: SvmCaps) -> bool {
    bit(caps.features as u64, 0)
}

/// Fn8000_000A_EDX[NRIPS] (bit 3): #VMEXIT saves the next sequential instruction pointer
/// (APM Vol. 2 §15.7.1).
pub open spec fn nrips(caps: SvmCaps) -> bool {
    bit(caps.features as u64, 3)
}

/// Fn8000_000A_EDX[VmcbClean] (bit 5): VMCB clean bits (APM Vol. 2 §15.15.1).
pub open spec fn vmcb_clean(caps: SvmCaps) -> bool {
    bit(caps.features as u64, 5)
}

/// Fn8000_000A_EDX[FlushByAsid] (bit 6): the TLB flushes of CR3 writes and CR4.PGE toggles
/// flush only the current ASID's entries, and TLB_CONTROL has its encodings 03h and 07h (APM
/// Vol. 2 §15.16.1).
pub open spec fn flush_by_asid(caps: SvmCaps) -> bool {
    bit(caps.features as u64, 6)
}

/// Fn8000_000A_EDX[DecodeAssists] (bit 7): decode assists (APM Vol. 2 §15.8).
pub open spec fn decode_assists(caps: SvmCaps) -> bool {
    bit(caps.features as u64, 7)
}

/// Fn8000_000A_EDX[SpecCtrl] (bit 20): SPEC_CTRL virtualization, with the guest's copy of SPEC_CTRL
/// at the VMCB's 2E0h (APM Vol. 2 §15.37.1).
pub open spec fn spec_ctrl_virt(caps: SvmCaps) -> bool {
    bit(caps.features as u64, 20)
}

/// Fn8000_000A_EDX[VNMI] (bit 25): NMI virtualization (APM Vol. 2 §15.21.10).
pub open spec fn vnmi(caps: SvmCaps) -> bool {
    bit(caps.features as u64, 25)
}

/// Fn8000_000A_EDX[HOST_MCE_OVERRIDE] (bit 23): while the host's CR4.MCE is 1, a machine check
/// that the processor can contain in a guest whose CR4.MCE is 0 results in #VMEXIT(MC). Without
/// it, some processors shut down on every machine check in such a guest (APM Vol. 2 §15.12.18).
pub open spec fn host_mce_override(caps: SvmCaps) -> bool {
    bit(caps.features as u64, 23)
}

/// CR4's reserved bits, which must be zero: 63:24, 19, and 15:13 (APM Vol. 2 §3.1.3, Figure
/// 3-7).
pub open spec fn cr4_reserved() -> u64 {
    mask(63, 24) | mask(19, 19) | mask(15, 13)
}

/// EFER's reserved bits: 63:25, 23:22, 19, 16, and 9, which must be zero, and 7:1, which read as
/// zero (APM Vol. 2 §3.1.7, Figure 3-9).
pub open spec fn efer_reserved() -> u64 {
    mask(63, 25) | mask(23, 22) | mask(19, 19) | mask(16, 16) | mask(9, 9) | mask(7, 1)
}

/// The capabilities name only CR4 and EFER bits that the architecture defines.
pub open spec fn wf(caps: SvmCaps) -> bool {
    &&& caps.cr4_supported & cr4_reserved() == 0
    &&& caps.efer_supported & efer_reserved() == 0
}

/// Whether `addr` is below the maximum supported physical address, as the physical addresses
/// that VMRUN checks must be (APM Vol. 2 §15.5.1).
pub open spec fn phys_addr_ok(caps: SvmCaps, addr: u64) -> bool {
    addr >> caps.phys_width == 0
}

/// Whether `addr` is canonical: bits 63 down to the most significant implemented bit, N-1 for
/// the linear address size N, are all zeros or all ones (APM Vol. 2 §1.1.3, §5.3.1).
pub open spec fn canonical(caps: SvmCaps, addr: u64) -> bool {
    let high = addr >> (caps.linear_width - 1) as u64;
    high == 0 || high == u64::MAX >> (caps.linear_width - 1) as u64
}

/// Whether `cr4` sets only bits whose features the processor supports, and so none of the bits
/// that must be zero, as VMRUN requires of the guest's CR4 (APM Vol. 2 §3.1.3, §15.5.1).
pub open spec fn cr4_ok(caps: SvmCaps, cr4: u64) -> bool {
    cr4 & !caps.cr4_supported == 0
}

/// Whether `efer` sets only bits whose features the processor supports, and so none of the bits
/// that must be zero, as VMRUN requires of the guest's EFER (APM Vol. 2 §3.1.7, §15.5.1).
pub open spec fn efer_ok(caps: SvmCaps, efer: u64) -> bool {
    efer & !caps.efer_supported == 0
}

} // verus!
