// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Writes to CR0, CR4, and XCR0 (SDM Vol. 3A §2.5, §2.6, and §12.8.5; Vol. 1 §13.3; and the
//! MOV, MOV CR, and XSETBV instruction references): which MOV-to-CR0, MOV-to-CR4, and XSETBV
//! executions fault (#GP), what MOV to CR0 leaves in CR0 and IA32_EFER, and which CR4 bits a
//! processor reserves.
//!
//! The predicates describe executions at CPL 0. MOV CR and XSETBV fault at CPL > 0, and XSETBV
//! with CR4.OSXSAVE = 0, before they can cause VM exits (Vol. 3C §28.1.1). In VMX non-root
//! operation, the checks of `vmx::exits` on the guest/host masks and the VMX fixed bits apply
//! as well, and MOV to CR4 is checked against the processor's own features, not the CPUID
//! values that a VMM presents.
//!
//! PAE paging is left out: with CR0.PG = 1, CR4.PAE = 1, and IA32_EFER.LME = 0, MOV to CR0 and
//! MOV to CR4 can also load the PDPTEs and fault on their reserved bits. So are the conditions
//! of SMXE in SMX operation and of KL, PKS, UINTR, LASS, LAM_SUP, and FRED beyond their bits
//! being reserved without their features, and the TLB invalidations that the writes cause.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::vmx::exits::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The state that MOV to CR0 and MOV to CR4 check.
pub struct CrState {
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub efer: u64,
    /// CS.L, which selects 64-bit mode while IA-32e mode is active.
    pub cs_l: bool,
    /// Whether TR holds a 16-bit TSS.
    pub tr_16bit: bool,
}

impl CrState {
    /// Whether IA-32e mode is active: IA32_EFER.LMA (bit 10).
    pub open spec fn ia32e(self) -> bool {
        bit(self.efer, 10)
    }

    /// Whether the processor is in 64-bit mode: IA-32e mode with CS.L.
    pub open spec fn mode64(self) -> bool {
        self.ia32e() && self.cs_l
    }
}

/// Whether MOV to CR0 with source `value` faults (#GP) (§2.5, §12.8.5, MOV CR). Outside 64-bit
/// mode the instruction writes a 32-bit operand, which `value` zero-extends. It faults when it
/// would:
/// - set a bit in 63:32;
/// - set PG (bit 31) without PE (bit 0), or NW (bit 29) without CD (bit 30);
/// - activate IA-32e mode, setting PG with IA32_EFER.LME (bit 8) set, while CR4.PAE (bit 5) is
///   0, CS.L is 1, or TR holds a 16-bit TSS;
/// - clear PG in 64-bit mode or while CR4.PCIDE (bit 17) is 1;
/// - clear WP (bit 16) while CR4.CET (bit 23) is 1.
pub open spec fn mov_to_cr0_faults(s: CrState, value: u64) -> bool {
    let activates = bit(s.efer, 8) && !bit(s.cr0, 31) && bit(value, 31);
    ||| value >> 32 != 0
    ||| bit(value, 31) && !bit(value, 0)
    ||| bit(value, 29) && !bit(value, 30)
    ||| activates && (!bit(s.cr4, 5) || s.cs_l || s.tr_16bit)
    ||| !bit(value, 31) && (s.mode64() || bit(s.cr4, 17))
    ||| !bit(value, 16) && bit(s.cr4, 23)
}

/// The CR0 bits that MOV to CR0 writes: PE, MP, EM, TS, ET, NE, WP, AM, NW, CD, and PG (bits 5:0,
/// 16, 18, and 31:29). Writes to the reserved bits 28:19, 17, and 15:6 are ignored (§2.5).
pub spec const CR0_DEFINED: u64 = 0xe005_003f;

/// CR0 after a MOV to CR0 with source `value` that doesn't fault: `value` in the defined bits,
/// with ET (bit 4) fixed to 1 (§2.5).
pub open spec fn cr0_after_mov(value: u64) -> u64 {
    (value & CR0_DEFINED) | 0x10
}

/// CR0 after a MOV to CR0 in VMX non-root operation with source `value` that neither causes a VM
/// exit nor faults, for CR0 guest/host mask `mask` and CR0 value `cr0` (Vol. 3C §28.3): the bits
/// that the mask sets keep their values, and the others take what MOV to CR0 writes.
pub open spec fn guest_cr0_after_mov(mask: u64, cr0: u64, value: u64) -> u64 {
    guest_cr_write(mask, cr0, cr0_after_mov(value))
}

/// IA32_EFER after a MOV to CR0 with source `value` that doesn't fault: the processor sets LMA
/// (bit 10) to LME (bit 8) ANDed with the new CR0.PG, activating or deactivating IA-32e mode
/// (§12.8.5).
pub open spec fn efer_after_mov_to_cr0(s: CrState, value: u64) -> u64 {
    if bit(s.efer, 8) && bit(value, 31) {
        s.efer | 0x400
    } else {
        s.efer & !0x400u64
    }
}

/// The processor features that CR4 bits beyond bits 10:0 need, each enumerated by CPUID. Every
/// Intel 64 processor supports bits 10:0: VME, PVI, TSD, DE, PSE, PAE, MCE, PGE, PCE, OSFXSR,
/// and OSXMMEXCPT (§2.5).
pub struct Cr4Features {
    /// UMIP (bit 11): CPUID.(EAX=07H,ECX=0):ECX.UMIP[bit 2].
    pub umip: bool,
    /// LA57 (bit 12): CPUID.(EAX=07H,ECX=0):ECX.LA57[bit 16].
    pub la57: bool,
    /// VMXE (bit 13): CPUID.01H:ECX.VMX[bit 5].
    pub vmx: bool,
    /// SMXE (bit 14): CPUID.01H:ECX.SMX[bit 6].
    pub smx: bool,
    /// FSGSBASE (bit 16): CPUID.(EAX=07H,ECX=0):EBX.FSGSBASE[bit 0].
    pub fsgsbase: bool,
    /// PCIDE (bit 17): CPUID.01H:ECX.PCID[bit 17].
    pub pcid: bool,
    /// OSXSAVE (bit 18): CPUID.01H:ECX.XSAVE[bit 26].
    pub xsave: bool,
    /// KL (bit 19): CPUID.(EAX=07H,ECX=0):ECX.KL[bit 23].
    pub key_locker: bool,
    /// SMEP (bit 20): CPUID.(EAX=07H,ECX=0):EBX.SMEP[bit 7].
    pub smep: bool,
    /// SMAP (bit 21): CPUID.(EAX=07H,ECX=0):EBX.SMAP[bit 20].
    pub smap: bool,
    /// PKE (bit 22): CPUID.(EAX=07H,ECX=0):ECX.PKU[bit 3].
    pub pku: bool,
    /// CET (bit 23): CPUID.(EAX=07H,ECX=0):ECX.CET_SS[bit 7] or EDX.CET_IBT[bit 20].
    pub cet: bool,
    /// PKS (bit 24): CPUID.(EAX=07H,ECX=0):ECX.PKS[bit 31].
    pub pks: bool,
    /// UINTR (bit 25): CPUID.(EAX=07H,ECX=0):EDX.UINTR[bit 5].
    pub uintr: bool,
    /// LASS (bit 27): CPUID.(EAX=07H,ECX=1):EAX.LASS[bit 6].
    pub lass: bool,
    /// LAM_SUP (bit 28): CPUID.(EAX=07H,ECX=1):EAX.LAM[bit 26].
    pub lam: bool,
    /// FRED (bit 32): CPUID.(EAX=07H,ECX=1):EAX.FRED[bit 17].
    pub fred: bool,
}

/// The CR4 bit `bit` if `supported`, and 0 otherwise.
pub open spec fn cr4_bit_if(supported: bool, bit: u64) -> u64 {
    if supported {
        bit
    } else {
        0
    }
}

/// The CR4 bits that a processor with features `f` supports; it reserves the others,
/// including bits 15, 26, 31:29, and 63:33 (§2.5).
pub open spec fn cr4_supported(f: Cr4Features) -> u64 {
    let umip = cr4_bit_if(f.umip, 0x800);
    let la57 = cr4_bit_if(f.la57, 0x1000);
    let vmxe = cr4_bit_if(f.vmx, 0x2000);
    let smxe = cr4_bit_if(f.smx, 0x4000);
    let fsgsbase = cr4_bit_if(f.fsgsbase, 0x1_0000);
    let pcide = cr4_bit_if(f.pcid, 0x2_0000);
    let osxsave = cr4_bit_if(f.xsave, 0x4_0000);
    let kl = cr4_bit_if(f.key_locker, 0x8_0000);
    let smep = cr4_bit_if(f.smep, 0x10_0000);
    let smap = cr4_bit_if(f.smap, 0x20_0000);
    let pke = cr4_bit_if(f.pku, 0x40_0000);
    let cet = cr4_bit_if(f.cet, 0x80_0000);
    let pks = cr4_bit_if(f.pks, 0x100_0000);
    let uintr = cr4_bit_if(f.uintr, 0x200_0000);
    let lass = cr4_bit_if(f.lass, 0x800_0000);
    let lam_sup = cr4_bit_if(f.lam, 0x1000_0000);
    let fred = cr4_bit_if(f.fred, 0x1_0000_0000);
    let features = umip | la57 | vmxe | smxe | fsgsbase | pcide | osxsave | kl | smep | smap;
    0x7ff | features | pke | cet | pks | uintr | lass | lam_sup | fred
}

/// Whether MOV to CR4 with source `value` faults (#GP) on a processor with features `f` (§2.5,
/// §12.8.5, MOV CR). Outside 64-bit mode the instruction writes a 32-bit operand, which `value`
/// zero-extends. It faults when it would:
/// - set a reserved bit;
/// - clear PAE (bit 5) or change LA57 (bit 12) while IA-32e mode is active;
/// - set PCIDE (bit 17) outside IA-32e mode, or while CR3 bits 11:0 aren't 0;
/// - set CET (bit 23) while CR0.WP (bit 16) is 0.
pub open spec fn mov_to_cr4_faults(f: Cr4Features, s: CrState, value: u64) -> bool {
    ||| value & !cr4_supported(f) != 0
    ||| s.ia32e() && (!bit(value, 5) || bit(value, 12) != bit(s.cr4, 12))
    ||| bit(value, 17) && !bit(s.cr4, 17) && (!s.ia32e() || s.cr3 & 0xfff != 0)
    ||| bit(value, 23) && !bit(s.cr0, 16)
}

/// Whether XSETBV with ECX = `ecx` and EDX:EAX = `value` faults (#GP) on a processor whose XCR0
/// state components are `supported`, CPUID.(EAX=0DH,ECX=0):EDX:EAX (Vol. 1 §13.3, XSETBV). It
/// faults when ECX isn't 0 (XCR0) or when the new XCR0 would:
/// - set a bit that `supported` doesn't;
/// - clear bit 0 (x87 state);
/// - set bit 2 (AVX) without bit 1 (SSE);
/// - set one of bits 4:3 (MPX) without the other;
/// - set bits 7:5 (AVX-512) other than all or none, or all without bits 2:1;
/// - set one of bits 18:17 (AMX) without the other.
///
/// The conditions cover the user state components through AMX's. `supported` must not
/// include later ones, whose conditions the model doesn't transcribe.
pub open spec fn xsetbv_faults(ecx: u32, value: u64, supported: u64) -> bool {
    ||| ecx != 0
    ||| value & !supported != 0
    ||| !bit(value, 0)
    ||| bit(value, 2) && !bit(value, 1)
    ||| bit(value, 3) != bit(value, 4)
    ||| bits(value, 7, 5) != 0 && (bits(value, 7, 5) != 7 || !bit(value, 2) || !bit(value, 1))
    ||| bit(value, 17) != bit(value, 18)
}

} // verus!
