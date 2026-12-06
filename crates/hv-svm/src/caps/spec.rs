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
}

/// The physical-address bits that memory encryption takes: PhysAddrReduction while SYSCFG's
/// MemEncryptionModEn turns it on, and none otherwise (§7.10.1).
pub open spec fn reduction(raw: Raw) -> u64 {
    if bit(raw.syscfg, 23) {
        (raw.cpuid_8000001f_ebx as u64 >> 6) & 0x3f
    } else {
        0
    }
}

/// hv-hwspec's capabilities of the processor that `raw` was read on. The CR4 and EFER bits are
/// those that every processor with long mode supports, CR4's bits 10:0 (VME, PVI, TSD, DE, PSE,
/// PAE, MCE, PGE, PCE, OSFXSR, and OSXMMEXCPT) and EFER's SCE, LME, and LMA (bits 0, 8, and 10),
/// with EFER.SVME (12) where CPUID enumerates SVM.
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
        cr4_supported: 0x7ff,
        efer_supported: if bit(raw.cpuid_80000001_ecx as u64, 2) {
            0x1501
        } else {
            0x501
        },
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
    &&& reduction(raw) < phys <= 52
    &&& caps.linear_width == 48 || caps.linear_width == 57
}

} // verus!
