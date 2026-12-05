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
//! hv-hwspec lets hv supply fewer CR4 and EFER bits than the processor supports. For now, the
//! capabilities name those that every processor with long mode supports, CR4's bits 10:0 and EFER's
//! SCE, LME, and LMA, with EFER.SVME where CPUID enumerates SVM. The bits whose features CPUID
//! enumerates come with VMRUN's checks, which read them.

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
    /// CPUID (EAX=07h, ECX=0) EBX: INVPCID (bit 10).
    pub cpuid_7_ebx: u32,
    /// CPUID (EAX=0Dh, ECX=1) EAX: XSAVES (bit 3).
    pub cpuid_d_1_eax: u32,
    /// CPUID 8000_0001h ECX: SVM (bit 2).
    pub cpuid_80000001_ecx: u32,
    /// CPUID 8000_0001h EDX: RDTSCP (bit 27) and LM (29).
    pub cpuid_80000001_edx: u32,
    /// CPUID 8000_0008h EAX: PhysAddrSize (bits 7:0), LinAddrSize (15:8), and GuestPhysAddrSize
    /// (23:16).
    pub cpuid_80000008_eax: u32,
    /// CPUID 8000_000Ah EAX, EBX, and EDX: SvmRev (EAX's bits 7:0), NASID, and the SVM features.
    pub cpuid_8000000a_eax: u32,
    pub cpuid_8000000a_ebx: u32,
    pub cpuid_8000000a_edx: u32,
    /// CPUID 8000_001Fh EBX: PhysAddrReduction (bits 11:6), the physical-address bits that memory
    /// encryption takes while it's on.
    pub cpuid_8000001f_ebx: u32,
    /// SYSCFG (C001_0010h), where CPUID 8000_001Fh EAX[0] enumerates SME: MemEncryptionModEn (bit
    /// 23) turns memory encryption on.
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
    /// above 52 bits or not above what memory encryption takes.
    AddressWidths,
}

/// The SVM capabilities of a processor that has everything hv needs (`spec::supported`):
/// `discover` makes them.
pub struct Caps {
    pub(crate) svm: SvmCaps,
    pub(crate) native: Native,
}

impl Caps {
    /// What discovery checked: nested paging, an ASID for guests, a physical-address width of at
    /// most 52 bits and a linear one of 48 or 57, and CR4 and EFER bits that the architecture
    /// defines.
    #[verifier::type_invariant]
    pub closed spec fn inv(&self) -> bool {
        &&& hv_hwspec::svm::caps::np(self.svm)
        &&& self.svm.nasid >= 2
        &&& self.svm.phys_width <= 52
        &&& self.svm.linear_width == 48 || self.svm.linear_width == 57
        &&& hv_hwspec::svm::caps::wf(self.svm)
    }

    /// The capabilities that VMRUN's checks depend on, which discovery checked (`inv`).
    pub fn svm(&self) -> (svm: &SvmCaps)
        ensures
            *svm == self@,
            hv_hwspec::svm::caps::np(*svm),
            svm.nasid >= 2,
            svm.phys_width <= 52,
            svm.linear_width == 48 || svm.linear_width == 57,
            hv_hwspec::svm::caps::wf(*svm),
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
        cr4_supported: 0x7ff,
        efer_supported: if bit(raw.cpuid_80000001_ecx as u64, 2) {
            0x1501
        } else {
            0x501
        },
    }
}

/// The physical-address bits that memory encryption takes (`spec::reduction`).
fn reduction(raw: &Raw) -> (r: u64)
    ensures
        r == spec::reduction(*raw),
{
    if bit(raw.syscfg, 23) {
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
    if !(reduction(raw) < phys && phys <= 52 && (svm.linear_width == 48 || svm.linear_width
        == 57)) {
        return Err(Missing::AddressWidths);
    }
    let native = Native {
        rdtscp: bit(raw.cpuid_80000001_edx as u64, 27),
        invpcid: bit(raw.cpuid_7_ebx as u64, 10),
        xsaves: bit(raw.cpuid_d_1_eax as u64, 3),
        user_wait: false,
    };
    Ok(Caps { svm, native })
}

} // verus!
