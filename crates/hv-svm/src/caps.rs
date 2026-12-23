// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! SVM capability discovery: what the processor's SVM implementation offers, as hv-hwspec's
//! `svm::caps::SvmCaps` states it (CPUID Fn8000_000A and the CPUID facts that VMRUN's checks
//! depend on), and whether hv can run on it.
//!
//! hv requires SVM that firmware left enabled (VM_CR.SVMDIS clear, §15.30.1), nested paging, and
//! an ASID for guests, and treats every other SVM feature as optional: the backend uses none of
//! them (docs/architecture/svm-control-blocks.md, "Capabilities"). QEMU's TCG emulates such a
//! processor, with 16 ASIDs (docs/nested-svm-probe.md).
//!
//! hv-hwspec lets hv supply fewer CR4 and EFER bits than the processor supports. The capabilities
//! name those that every processor with long mode supports, CR4's bits 10:0 and EFER's SCE, LME,
//! and LMA, and those whose features CPUID enumerates and that a guest of hv's may use (`spec`).
//! They leave out CR4.CET, since hv hides CET from every guest for now, and EFER's bits for
//! features that hv doesn't support, LMSLE's among them. The capabilities also say whether the
//! processor has INVLPGB, which every VMCB then intercepts (`intercepts::Vectors::of`).

use hv_hwspec::svm::caps::SvmCaps;
use hv_virt::caps::Native;
use vstd::prelude::*;

use crate::bits::bit;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// What discovery reads: CPUID registers, and two MSRs. A CPUID leaf above the processor's
/// maximum reads as 0 here, as does an MSR that the processor doesn't enumerate.
#[derive(Clone, Copy, Debug)]
pub struct Raw {
    /// CPUID (EAX=01h) ECX: PCID (bit 17) and XSAVE (26).
    pub cpuid_1_ecx: u32,
    /// CPUID (EAX=07h, ECX=0) EBX: FSGSBASE (bit 0), SMEP (7), INVPCID (10), and SMAP (20).
    pub cpuid_7_ebx: u32,
    /// CPUID (EAX=07h, ECX=0) ECX: UMIP (bit 2), PKU (3), and LA57 (16).
    pub cpuid_7_ecx: u32,
    /// CPUID (EAX=0Dh, ECX=1) EAX: XSAVES (bit 3).
    pub cpuid_d_1_eax: u32,
    /// CPUID 8000_0001h ECX: SVM (bit 2) and TCE (17).
    pub cpuid_80000001_ecx: u32,
    /// CPUID 8000_0001h EDX: NX (bit 20), FFXSR (25), RDTSCP (27), and LM (29).
    pub cpuid_80000001_edx: u32,
    /// CPUID 8000_0008h EAX: PhysAddrSize (bits 7:0), LinAddrSize (15:8), and GuestPhysAddrSize
    /// (23:16).
    pub cpuid_80000008_eax: u32,
    /// CPUID 8000_0008h EBX: INVLPGB and TLBSYNC (bit 3).
    pub cpuid_80000008_ebx: u32,
    /// CPUID 8000_000Ah EAX, EBX, and EDX: SvmRev (EAX's bits 7:0), NASID, and the SVM features.
    pub cpuid_8000000a_eax: u32,
    pub cpuid_8000000a_ebx: u32,
    pub cpuid_8000000a_edx: u32,
    /// CPUID 8000_001Fh EBX: PhysAddrReduction (bits 11:6), the physical-address bits that memory
    /// encryption takes while it's on.
    pub cpuid_8000001f_ebx: u32,
    /// CPUID 8000_0021h EAX: Automatic IBRS (bit 8).
    pub cpuid_80000021_eax: u32,
    /// SYSCFG (C001_0010h), where CPUID 8000_001Fh EAX[0] enumerates SME: MemEncryptionModEn (bit
    /// 23) turns memory encryption on, and HostMultiKeyMemEncrModeEn (bit 26) turns it on with
    /// several keys (SME-MK, which extends SME, §7.10.9).
    pub syscfg: u64,
    /// VM_CR (C001_0114h), where CPUID enumerates SVM: SVMDIS (bit 4).
    pub vm_cr: u64,
}

/// What a processor lacks that hv needs from SVM.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Missing {
    /// CPUID doesn't enumerate SVM (Fn8000_0001_ECX[2]).
    Svm,
    /// Firmware disabled SVM: VM_CR.SVMDIS makes EFER.SVME a bit that must be zero (§15.30.1).
    Disabled,
    /// CPUID doesn't enumerate nested paging (Fn8000_000A_EDX[0]).
    NestedPaging,
    /// The processor has no ASID for guests, since ASID 0 is the host's (Fn8000_000A_EBX < 2).
    Asids,
    /// CPUID reports a linear-address width other than 48 or 57 bits, or a physical-address width
    /// above 52 bits or, after what memory encryption takes, below 36, the least that nested paging
    /// takes, as EPT does.
    AddressWidths,
}

/// The SVM capabilities of a processor that has everything hv needs (`spec::supported`):
/// `discover` makes them.
pub struct Caps {
    pub(crate) svm: SvmCaps,
    pub(crate) native: Native,
    pub(crate) invlpgb: bool,
    pub(crate) page_1g: bool,
}

impl Caps {
    /// What discovery checked: nested paging, an ASID for guests, a physical-address width of 36 to
    /// 52 bits, after what memory encryption takes, and a linear one of 48 or 57, and CR4 and EFER
    /// bits that the architecture defines, EFER.LMA (bit 10) among the supported ones.
    #[verifier::type_invariant]
    pub closed spec fn inv(&self) -> bool {
        &&& hv_hwspec::svm::caps::np(self.svm)
        &&& self.svm.nasid >= 2
        &&& 36 <= self.svm.phys_width <= 52
        &&& self.svm.linear_width == 48 || self.svm.linear_width == 57
        &&& hv_hwspec::svm::caps::wf(self.svm)
        &&& self.svm.efer_supported & 0x400 != 0
    }

    /// The capabilities that VMRUN's checks depend on, which discovery checked (`inv`).
    pub fn svm(&self) -> (svm: &SvmCaps)
        ensures
            *svm == self@,
            hv_hwspec::svm::caps::np(*svm),
            svm.nasid >= 2,
            36 <= svm.phys_width <= 52,
            svm.linear_width == 48 || svm.linear_width == 57,
            hv_hwspec::svm::caps::wf(*svm),
            svm.efer_supported & 0x400 != 0,
    {
        proof {
            use_type_invariant(self);
        }
        &self.svm
    }

    /// The instructions that guests can run natively (`spec::native`): RDTSCP, INVPCID, and XSAVES
    /// and XRSTORS where CPUID enumerates them, since hv doesn't intercept them. AMD has no
    /// user-wait instructions.
    pub fn native(&self) -> (n: Native)
        ensures
            n == self.spec_native(),
    {
        self.native
    }

    /// Whether the processor has INVLPGB and TLBSYNC (Fn8000_0008_EBX[3]), so that every VMCB
    /// intercepts INVLPGB, whose intercept bit is reserved elsewhere (`spec::invlpgb`).
    pub fn invlpgb(&self) -> (r: bool)
        ensures
            r == self.spec_invlpgb(),
    {
        self.invlpgb
    }

    /// Whether nested paging can map 1-GByte pages (Page1GB, Fn8000_0001_EDX[26]), as the root's
    /// identity NPT may where every CPU can (`spec::page_1g`).
    pub fn page_1g(&self) -> (r: bool)
        ensures
            r == self.spec_page_1g(),
    {
        self.page_1g
    }
}

/// `bits` if `on`, and 0 otherwise (`spec::flag`).
fn flag(on: bool, bits: u64) -> (r: u64)
    ensures
        r == spec::flag(on, bits),
{
    if on {
        bits
    } else {
        0
    }
}

/// The CR4 bits that the capabilities supply for the processor that `raw` was read on
/// (`spec::cr4_supported`).
fn cr4_supported(raw: &Raw) -> (r: u64)
    ensures
        r == spec::cr4_supported(*raw),
{
    let (ecx1, ebx7, ecx7) = (
        raw.cpuid_1_ecx as u64,
        raw.cpuid_7_ebx as u64,
        raw.cpuid_7_ecx as u64,
    );
    let (umip, la57, fsgsbase) = (
        flag(bit(ecx7, 2), 0x800),
        flag(bit(ecx7, 16), 0x1000),
        flag(bit(ebx7, 0), 0x1_0000),
    );
    let (pcide, osxsave) = (flag(bit(ecx1, 17), 0x2_0000), flag(bit(ecx1, 26), 0x4_0000));
    let (smep, smap, pke) = (
        flag(bit(ebx7, 7), 0x10_0000),
        flag(bit(ebx7, 20), 0x20_0000),
        flag(bit(ecx7, 3), 0x40_0000),
    );
    0x7ff | umip | la57 | fsgsbase | pcide | osxsave | smep | smap | pke
}

/// The EFER bits that the capabilities supply for the processor that `raw` was read on
/// (`spec::efer_supported`).
fn efer_supported(raw: &Raw) -> (r: u64)
    ensures
        r == spec::efer_supported(*raw),
{
    let (ecx, edx) = (raw.cpuid_80000001_ecx as u64, raw.cpuid_80000001_edx as u64);
    0x501 | flag(bit(ecx, 2), 0x1000) | flag(bit(edx, 20), 0x800) | flag(bit(edx, 25), 0x4000)
        | flag(bit(ecx, 17), 0x8000) | flag(bit(raw.cpuid_80000021_eax as u64, 8), 0x20_0000)
}

/// Fills hv-hwspec's `SvmCaps` from `raw` (`spec::svm_caps`).
fn svm_caps(raw: &Raw) -> (svm: SvmCaps)
    ensures
        svm == spec::svm_caps(*raw),
{
    let widths = raw.cpuid_80000008_eax as u64;
    let phys = widths & 0xff;
    let guest_phys = (widths >> 16) & 0xff;
    SvmCaps {
        revision: (raw.cpuid_8000000a_eax & 0xff) as u8,
        nasid: raw.cpuid_8000000a_ebx,
        features: raw.cpuid_8000000a_edx,
        long_mode: bit(raw.cpuid_80000001_edx as u64, 29),
        phys_width: phys.saturating_sub(reduction(raw)),
        linear_width: (widths >> 8) & 0xff,
        guest_phys_width: if guest_phys == 0 {
            phys
        } else {
            guest_phys
        },
        cr4_supported: cr4_supported(raw),
        efer_supported: efer_supported(raw),
    }
}

/// The physical-address bits that memory encryption takes (`spec::reduction`).
fn reduction(raw: &Raw) -> (r: u64)
    ensures
        r == spec::reduction(*raw),
{
    if bit(raw.syscfg, 23) || bit(raw.syscfg, 26) {
        (raw.cpuid_8000001f_ebx as u64 >> 6) & 0x3f
    } else {
        0
    }
}

/// Discovers the SVM capabilities of the processor that `raw` was read on, or what it lacks that hv
/// needs. The capabilities name only CR4 and EFER bits that the architecture defines, and on a
/// processor that has everything, a WRMSR can set EFER.SVME (`svm::enable::svme_settable`).
pub fn discover(raw: &Raw) -> (r: Result<Caps, Missing>)
    ensures
        r is Ok <==> spec::supported(*raw),
        r matches Ok(caps) ==> caps@ == spec::svm_caps(*raw) && caps.spec_native() == spec::native(
            *raw,
        ) && caps.spec_invlpgb() == spec::invlpgb(*raw) && caps.spec_page_1g() == spec::page_1g(
            *raw,
        ),
        hv_hwspec::svm::caps::wf(spec::svm_caps(*raw)),
        r is Ok ==> hv_hwspec::svm::enable::svme_settable(spec::svm_caps(*raw), raw.vm_cr),
{
    proof {
        proofs::lemma_wf(*raw);
        proofs::lemma_settable(*raw);
    }
    let svm = svm_caps(raw);
    if !bit(raw.cpuid_80000001_ecx as u64, 2) {
        return Err(Missing::Svm);
    }
    if bit(raw.vm_cr, 4) {
        return Err(Missing::Disabled);
    }
    if !bit(svm.features as u64, 0) {
        return Err(Missing::NestedPaging);
    }
    if svm.nasid < 2 {
        return Err(Missing::Asids);
    }
    let phys = raw.cpuid_80000008_eax as u64 & 0xff;
    if !(36 <= phys && reduction(raw) <= phys - 36 && phys <= 52 && (svm.linear_width == 48
        || svm.linear_width == 57)) {
        return Err(Missing::AddressWidths);
    }
    let edx = raw.cpuid_80000001_edx as u64;
    let native = Native {
        rdtscp: bit(edx, 27),
        invpcid: bit(raw.cpuid_7_ebx as u64, 10),
        xsaves: bit(raw.cpuid_d_1_eax as u64, 3),
        user_wait: false,
    };
    let invlpgb = bit(raw.cpuid_80000008_ebx as u64, 3);
    Ok(Caps { svm, native, invlpgb, page_1g: bit(edx, 26) })
}

} // verus!
