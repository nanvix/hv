// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-hwspec's SVM capabilities from what discovery reads, and the processors that hv runs on.

use hv_hwspec::bits::bit;
use hv_hwspec::svm::caps::{SvmCaps, np};
use hv_virt::caps::Native;
use vstd::prelude::*;

use super::{Caps, Raw};

verus! {

impl View for Caps {
    type V = SvmCaps;

    open(crate) spec fn view(&self) -> SvmCaps {
        self.svm
    }
}

impl Caps {
    /// The instructions that guests can run natively, which `discover` read (`native`).
    pub open(crate) spec fn spec_native(&self) -> Native {
        self.native
    }

    /// Whether the processor has INVLPGB, which `discover` read (`invlpgb`).
    pub open(crate) spec fn spec_invlpgb(&self) -> bool {
        self.invlpgb
    }

    /// Whether nested paging can map 1-GByte pages, which `discover` read (`page_1g`).
    pub open(crate) spec fn spec_page_1g(&self) -> bool {
        self.page_1g
    }
}

/// `bits` if `on`, and 0 otherwise.
pub open spec fn flag(on: bool, bits: u64) -> u64 {
    if on {
        bits
    } else {
        0
    }
}

/// The CR4 bits that hv supplies for the processor that `raw` was read on (§3.1.3): bits 10:0,
/// which every processor with long mode supports (VME, PVI, TSD, DE, PSE, PAE, MCE, PGE, PCE,
/// OSFXSR, and OSXMMEXCPT), and the bits of the features that CPUID enumerates: UMIP (bit 11,
/// leaf 07h's ECX[2]), LA57 (12, ECX[16]), FSGSBASE (16, EBX[0]), PCIDE (17, leaf 01h's ECX[17]),
/// OSXSAVE (18, ECX[26]), SMEP (20, leaf 07h's EBX[7]), SMAP (21, EBX[20]), and PKE (22, ECX[3]).
/// CET (23) stays out: hv hides CET from every guest for now.
pub open spec fn cr4_supported(raw: Raw) -> u64 {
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

/// The EFER bits that hv supplies for the processor that `raw` was read on (§3.1.7): SCE, LME,
/// and LMA (bits 0, 8, and 10), which every processor with long mode supports, and SVME (12,
/// Fn8000_0001_ECX[2]), NXE (11, EDX[20]), FFXSR (14, EDX[25]), TCE (15, ECX[17]), and AIBRSE
/// (21, Fn8000_0021_EAX[8]) where CPUID enumerates their features.
pub open spec fn efer_supported(raw: Raw) -> u64 {
    let (ecx, edx) = (raw.cpuid_80000001_ecx as u64, raw.cpuid_80000001_edx as u64);
    0x501 | flag(bit(ecx, 2), 0x1000) | flag(bit(edx, 20), 0x800) | flag(bit(edx, 25), 0x4000)
        | flag(bit(ecx, 17), 0x8000) | flag(bit(raw.cpuid_80000021_eax as u64, 8), 0x20_0000)
}

/// Whether the processor that `raw` was read on has INVLPGB and TLBSYNC (Fn8000_0008_EBX[3]).
pub open spec fn invlpgb(raw: Raw) -> bool {
    bit(raw.cpuid_80000008_ebx as u64, 3)
}

/// Whether the processor that `raw` was read on maps 1-GByte pages (Page1GB, Fn8000_0001_EDX[26]),
/// which nested paging's tables may then hold too (docs/architecture/svm-events-and-paging.md,
/// "Nested paging").
pub open spec fn page_1g(raw: Raw) -> bool {
    bit(raw.cpuid_80000001_edx as u64, 26)
}

/// The physical-address bits that memory encryption takes: PhysAddrReduction while SYSCFG turns it
/// on, and none otherwise. MemEncryptionModEn turns on SME (§7.10.1), and
/// HostMultiKeyMemEncrModeEn SME-MK, with several keys, whose key ID those bits hold (§7.10.9), so
/// that each frame has an address for every key.
pub open spec fn reduction(raw: Raw) -> u64 {
    if bit(raw.syscfg, 23) || bit(raw.syscfg, 26) {
        (raw.cpuid_8000001f_ebx as u64 >> 6) & 0x3f
    } else {
        0
    }
}

/// hv-hwspec's capabilities of the processor that `raw` was read on, with the CR4 and EFER bits
/// that hv supplies (`cr4_supported`, `efer_supported`).
pub open spec fn svm_caps(raw: Raw) -> SvmCaps {
    let widths = raw.cpuid_80000008_eax as u64;
    let phys = widths & 0xff;
    let guest_phys = (widths >> 16) & 0xff;
    SvmCaps {
        revision: (raw.cpuid_8000000a_eax & 0xff) as u8,
        nasid: raw.cpuid_8000000a_ebx,
        features: raw.cpuid_8000000a_edx,
        long_mode: bit(raw.cpuid_80000001_edx as u64, 29),
        phys_width: if reduction(raw) <= phys {
            (phys - reduction(raw)) as u64
        } else {
            0
        },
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

/// The instructions that guests of the processor that `raw` was read on run natively: RDTSCP
/// (Fn8000_0001_EDX[27]), INVPCID (leaf 07h's EBX[10]), and XSAVES and XRSTORS (leaf 0Dh's
/// EAX[3]).
pub open spec fn native(raw: Raw) -> Native {
    Native {
        rdtscp: bit(raw.cpuid_80000001_edx as u64, 27),
        invpcid: bit(raw.cpuid_7_ebx as u64, 10),
        xsaves: bit(raw.cpuid_d_1_eax as u64, 3),
        user_wait: false,
    }
}

/// hv runs on the processor that `raw` was read on: CPUID enumerates SVM and nested paging,
/// firmware left SVM enabled (VM_CR.SVMDIS clear), guests have an ASID, and the address widths are
/// ones that hv's paging handles.
pub open spec fn supported(raw: Raw) -> bool {
    let caps = svm_caps(raw);
    let phys = raw.cpuid_80000008_eax as u64 & 0xff;
    &&& bit(raw.cpuid_80000001_ecx as u64, 2)
    &&& !bit(raw.vm_cr, 4)
    &&& np(caps)
    &&& caps.nasid >= 2
    &&& reduction(raw) + 36 <= phys <= 52
    &&& caps.linear_width == 48 || caps.linear_width == 57
}

} // verus!
