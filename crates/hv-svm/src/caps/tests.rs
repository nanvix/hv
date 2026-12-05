// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// A processor with nested paging. Its leaf 8000_000Ah is the one that QEMU's TCG emulates, as the
/// SVM probe read it (docs/nested-svm-probe.md): revision 1, 16 ASIDs, and nested paging, VGIF, and
/// the VMCB address check. The other leaves hold a typical set of features, with a 40-bit physical
/// and a 48-bit linear address width.
const NPT: Raw = Raw {
    // INVPCID.
    cpuid_7_ebx: 1 << 10,
    // XSAVES.
    cpuid_d_1_eax: 1 << 3,
    // SVM.
    cpuid_80000001_ecx: 1 << 2,
    // RDTSCP and LM.
    cpuid_80000001_edx: (1 << 27) | (1 << 29),
    cpuid_80000008_eax: 0x3028,
    cpuid_8000000a_eax: 1,
    cpuid_8000000a_ebx: 16,
    cpuid_8000000a_edx: 0x1001_0001,
    cpuid_8000001f_ebx: 0,
    syscfg: 0,
    vm_cr: 0,
};

#[test]
fn a_processor_with_nested_paging_is_supported() {
    let caps = discover(&NPT).unwrap();
    let svm = caps.svm();
    assert_eq!(
        (svm.revision, svm.nasid, svm.features),
        (1, 16, 0x1001_0001)
    );
    assert!(svm.long_mode);
    assert_eq!(
        (svm.phys_width, svm.linear_width, svm.guest_phys_width),
        (40, 48, 40)
    );
    // CR4's bits 10:0, and EFER's SCE (0), LME (8), LMA (10), and SVME (12).
    assert_eq!((svm.cr4_supported, svm.efer_supported), (0x7ff, 0x1501));
    let all = Native {
        rdtscp: true,
        invpcid: true,
        xsaves: true,
        user_wait: false,
    };
    assert_eq!(caps.native(), all);
}

#[test]
fn hv_refuses_a_processor_that_lacks_what_it_needs() {
    let missing = |raw: Raw| discover(&raw).err();
    let no_svm = Raw {
        cpuid_80000001_ecx: 0,
        ..NPT
    };
    assert_eq!(missing(no_svm), Some(Missing::Svm));
    // SVMDIS, and LOCK without it, as under WHPX.
    assert_eq!(missing(Raw { vm_cr: 0x10, ..NPT }), Some(Missing::Disabled));
    assert_eq!(missing(Raw { vm_cr: 0x8, ..NPT }), None);
    let no_npt = Raw {
        cpuid_8000000a_edx: 0x1001_0000,
        ..NPT
    };
    assert_eq!(missing(no_npt), Some(Missing::NestedPaging));
    let one_asid = Raw {
        cpuid_8000000a_ebx: 1,
        ..NPT
    };
    assert_eq!(missing(one_asid), Some(Missing::Asids));
    // A 53-bit physical width, a 40-bit linear one, and no physical width at all.
    for widths in [0x3035, 0x2828, 0x3000] {
        let raw = Raw {
            cpuid_80000008_eax: widths,
            ..NPT
        };
        assert_eq!(missing(raw), Some(Missing::AddressWidths), "{widths:#x}");
    }
}

#[test]
fn memory_encryption_narrows_the_physical_width() {
    // PhysAddrReduction 5, which counts only while SYSCFG's MemEncryptionModEn (bit 23) is set.
    let sme = Raw {
        cpuid_8000001f_ebx: 5 << 6,
        ..NPT
    };
    assert_eq!(discover(&sme).unwrap().svm().phys_width, 40);
    let on = Raw {
        syscfg: 1 << 23,
        ..sme
    };
    let caps = discover(&on).unwrap();
    assert_eq!(
        (caps.svm().phys_width, caps.svm().guest_phys_width),
        (35, 40)
    );
    // A reduction that takes every bit.
    let all = Raw {
        cpuid_8000001f_ebx: 40 << 6,
        ..on
    };
    assert_eq!(discover(&all).err(), Some(Missing::AddressWidths));
}
