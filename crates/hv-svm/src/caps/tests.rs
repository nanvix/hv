// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::fixtures::NPT;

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
    // CR4's bits 10:0 with UMIP (11), FSGSBASE (16), OSXSAVE (18), SMEP (20), and SMAP (21);
    // EFER's SCE (0), LME (8), LMA (10), NXE (11), and SVME (12).
    assert_eq!((svm.cr4_supported, svm.efer_supported), (0x35_0fff, 0x1d01));
    let all = Native {
        rdtscp: true,
        invpcid: true,
        xsaves: true,
        user_wait: false,
    };
    assert_eq!(caps.native(), all);
    assert!(!caps.invlpgb());
}

/// A processor with nested paging and none of the CR4 and EFER features that CPUID enumerates.
const BARE: Raw = Raw {
    cpuid_1_ecx: 0,
    cpuid_7_ebx: 0,
    cpuid_7_ecx: 0,
    cpuid_80000001_edx: 1 << 29,
    ..NPT
};

/// A CPUID feature, as a setter, and the CR4 or EFER bit that it adds.
type Case = (fn(&mut Raw), u64);

#[test]
fn each_feature_that_cpuid_enumerates_adds_its_cr4_or_efer_bit() {
    let masks = |raw: Raw| {
        let caps = discover(&raw).unwrap();
        (caps.svm().cr4_supported, caps.svm().efer_supported)
    };
    assert_eq!(masks(BARE), (0x7ff, 0x1501));
    // UMIP, LA57, FSGSBASE, PCID, XSAVE, SMEP, SMAP, and PKU.
    let cr4: [Case; 8] = [
        (|r| r.cpuid_7_ecx = 1 << 2, 1 << 11),
        (|r| r.cpuid_7_ecx = 1 << 16, 1 << 12),
        (|r| r.cpuid_7_ebx = 1 << 0, 1 << 16),
        (|r| r.cpuid_1_ecx = 1 << 17, 1 << 17),
        (|r| r.cpuid_1_ecx = 1 << 26, 1 << 18),
        (|r| r.cpuid_7_ebx = 1 << 7, 1 << 20),
        (|r| r.cpuid_7_ebx = 1 << 20, 1 << 21),
        (|r| r.cpuid_7_ecx = 1 << 3, 1 << 22),
    ];
    for (set, bit) in cr4 {
        let mut raw = BARE;
        set(&mut raw);
        assert_eq!(masks(raw), (0x7ff | bit, 0x1501), "{bit:#x}");
    }
    // NX, FFXSR, TCE, and Automatic IBRS.
    let efer: [Case; 4] = [
        (|r| r.cpuid_80000001_edx |= 1 << 20, 1 << 11),
        (|r| r.cpuid_80000001_edx |= 1 << 25, 1 << 14),
        (|r| r.cpuid_80000001_ecx |= 1 << 17, 1 << 15),
        (|r| r.cpuid_80000021_eax = 1 << 8, 1 << 21),
    ];
    for (set, bit) in efer {
        let mut raw = BARE;
        set(&mut raw);
        assert_eq!(masks(raw), (0x7ff, 0x1501 | bit), "{bit:#x}");
    }
    // CET's (leaf 07h's ECX[7]) adds nothing: hv hides CET.
    let cet = Raw {
        cpuid_7_ecx: 1 << 7,
        ..BARE
    };
    assert_eq!(masks(cet), (0x7ff, 0x1501));
}

#[test]
fn discovery_says_whether_the_processor_has_invlpgb() {
    let invlpgb = Raw {
        cpuid_80000008_ebx: 1 << 3,
        ..NPT
    };
    assert!(discover(&invlpgb).unwrap().invlpgb());
}

#[test]
fn discovery_says_whether_nested_paging_maps_1_gbyte_pages() {
    assert!(!discover(&BARE).unwrap().page_1g());
    let page_1g = Raw {
        cpuid_80000001_edx: (1 << 29) | (1 << 26),
        ..BARE
    };
    assert!(discover(&page_1g).unwrap().page_1g());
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
    // A 53-bit physical width, a 35-bit one, a 40-bit linear one, and no physical width at all.
    for widths in [0x3035, 0x3023, 0x2828, 0x3000] {
        let raw = Raw {
            cpuid_80000008_eax: widths,
            ..NPT
        };
        assert_eq!(missing(raw), Some(Missing::AddressWidths), "{widths:#x}");
    }
}

#[test]
fn memory_encryption_narrows_the_physical_width() {
    // PhysAddrReduction 4, which counts only while SYSCFG's MemEncryptionModEn (bit 23) is set, or
    // HostMultiKeyMemEncrModeEn (bit 26).
    let sme = Raw {
        cpuid_8000001f_ebx: 4 << 6,
        ..NPT
    };
    assert_eq!(discover(&sme).unwrap().svm().phys_width, 40);
    for enable in [1 << 23, 1 << 26] {
        let on = Raw {
            syscfg: enable,
            ..sme
        };
        let caps = discover(&on).unwrap();
        assert_eq!(
            (caps.svm().phys_width, caps.svm().guest_phys_width),
            (36, 40)
        );
        // A reduction that leaves fewer than 36 bits, and one that takes every bit.
        for reduction in [5, 40] {
            let narrow = Raw {
                cpuid_8000001f_ebx: reduction << 6,
                ..on
            };
            assert_eq!(discover(&narrow).err(), Some(Missing::AddressWidths));
        }
    }
}
