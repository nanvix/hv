// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use hv_abi_verus::policy::LEAF_1_APIC;

const ALL: [u32; 4] = [u32::MAX; 4];

fn entry(leaf: u32, subleaf: Option<u32>, result: [u32; 4]) -> CpuidEntry {
    CpuidEntry {
        leaf,
        subleaf: subleaf.unwrap_or(0),
        significant: subleaf.is_some(),
        result,
    }
}

#[test]
fn support_offers_the_allowlisted_features() {
    // An all-ones CPU gets exactly hv-abi's allowlist, as it changes.
    assert_eq!(support(1, 0, ALL), LEAF_1_OFFERED);
    assert_eq!(support(7, 0, ALL), LEAF_7_0_OFFERED);
    assert_eq!(support(7, 3, ALL), [0; 4]);
    assert_eq!(support(0x8000_0001, 0, ALL), LEAF_8000_0001_OFFERED);
    assert_eq!(
        support(0x8000_0008, 0, [0x3027, 0x1200, 7, 0]),
        [0x3027, 0x1200, 0, 0]
    );
    assert_eq!(support(0x1a, 0, ALL), [0; 4]);
}

#[test]
fn an_amd_cpus_speculation_controls_are_offered_but_virt_ssbd_is_not() {
    let amd = support(0x8000_0008, 0, [0x3030, u32::MAX, 0, 0]);
    assert_eq!(amd[1], LEAF_8000_0008_OFFERED[1]);
    // IBPB (12), IBRS (14), STIBP (15), SSBD (24), and PSFD (28), with the hints (16 to 19) and
    // SSB_NO (26), BTC_NO (29), and IBPB_RET (30).
    for bit in [12, 14, 15, 16, 17, 18, 19, 24, 26, 28, 29, 30] {
        assert_ne!(amd[1] & (1 << bit), 0, "EBX bit {bit}");
    }
    // VIRT_SSBD (25), INVLPGB and TLBSYNC (3), RDPRU (4), IRPERF (1), and PPIN (23).
    for bit in [1, 3, 4, 23, 25] {
        assert_eq!(amd[1] & (1 << bit), 0, "EBX bit {bit}");
    }
    // A CPU that doesn't enumerate a control doesn't offer it.
    assert_eq!(support(0x8000_0008, 0, [0x3030, 0x1000, 0, 0])[1], 0x1000);
    assert!(admits(
        entry(0x8000_0008, None, [0x3030, 0x0100_5000, 0, 0]),
        amd
    ));
    assert!(!admits(
        entry(0x8000_0008, None, [0x3030, 0x0200_0000, 0, 0]),
        amd
    ));
}

#[test]
fn support_keeps_the_xsave_layout_of_a_childs_components() {
    assert_eq!(
        support(0xd, 0, [0x2ff, 0x340, 0xa88, 0]),
        [0x2e7, 0, 0xa88, 0]
    );
    assert_eq!(support(0xd, 1, [0x1f, 0x500, 0x100, 0]), [0xf, 0, 0, 0]);
    assert_eq!(support(0xd, 2, [0x100, 0x240, 0, 0]), [0x100, 0x240, 0, 0]);
    assert_eq!(support(0xd, 9, [8, 0xa80, 0, 0]), [8, 0xa80, 0, 0]);
    assert_eq!(support(0xd, 3, [0x40, 0x3c0, 0, 0]), [0; 4]);
    assert_eq!(support(0xd, 18, [0x2000, 0, 2, 0]), [0; 4]);
}

#[test]
fn admits_features_that_hv_offers() {
    let cpu = support(1, 0, ALL);
    assert!(admits(
        entry(1, None, [0x906a4, 0x0010_0800, 0x200, 0x40]),
        cpu
    ));
    assert!(!admits(entry(1, None, [0, 0, 0x20, 0]), cpu));
    let cpu = support(7, 0, ALL);
    assert!(admits(entry(7, Some(0), [2, 0x10, 0, 0]), cpu));
    assert!(!admits(entry(7, None, [0, 0, 0, 0]), cpu));
    // WAITPKG (ECX bit 5), which hv doesn't offer.
    assert!(!admits(entry(7, Some(0), [0, 0, 0x20, 0]), cpu));
}

#[test]
fn admits_the_tsc_deadline_mode_of_hvs_local_apic_on_every_cpu() {
    // CPUID.01H:ECX's TSC-deadline mode, which GET_SUPPORTED_CPUID never reports, on a CPU that
    // has it or not.
    for host in [ALL, [0; 4]] {
        let cpu = support(1, 0, host);
        assert_eq!(cpu[2] & LEAF_1_APIC[2], 0);
        assert!(admits(entry(1, None, [0, 0, 1 << 24, 0]), cpu));
        assert!(admits(entry(1, Some(0), [0, 0, 1 << 24, 0]), cpu));
    }
    // Leaf 1's alone: leaf 7's ECX bit 24, bus-lock detection, isn't offered.
    assert!(!admits(
        entry(7, Some(0), [0, 0, 1 << 24, 0]),
        support(7, 0, ALL)
    ));
}

#[test]
fn admits_no_wider_addresses_than_the_cpus() {
    let cpu = support(0x8000_0008, 0, [0x3027, 0, 0, 0]);
    assert!(admits(entry(0x8000_0008, None, [0x3024, 0, 0x7, 0]), cpu));
    assert!(!admits(entry(0x8000_0008, None, [0x3028, 0, 0, 0]), cpu));
    assert!(!admits(entry(0x8000_0008, None, [0x3127, 0, 0, 0]), cpu));
}

#[test]
fn admits_a_childs_xsave_components_in_the_cpus_layout() {
    let cpu = support(0xd, 0, [0x2e7, 0, 0xa88, 0]);
    assert!(admits(entry(0xd, Some(0), [0x7, 0x340, 0x340, 0]), cpu));
    assert!(!admits(
        entry(0xd, Some(0), [0x207, 0, 0, 0]),
        support(0xd, 0, [0x7, 0, 0x340, 0])
    ));
    assert!(!admits(entry(0xd, Some(0), [0x7, 0, 0, 1]), cpu));
    assert!(!admits(entry(0xd, None, [0x7, 0, 0, 0]), cpu));
    let cpu = support(0xd, 1, [0x1f, 0, 0, 0]);
    assert!(admits(entry(0xd, Some(1), [0xf, 0x500, 0, 0]), cpu));
    assert!(!admits(entry(0xd, Some(1), [0x1f, 0, 0, 0]), cpu));
    let cpu = support(0xd, 2, [0x100, 0x240, 0, 0]);
    assert!(admits(entry(0xd, Some(2), [0x100, 0x240, 0, 0]), cpu));
    assert!(!admits(entry(0xd, Some(2), [0x100, 0x280, 0, 0]), cpu));
    assert!(admits(
        entry(0xd, Some(3), [0; 4]),
        support(0xd, 3, [0x40, 0x3c0, 0, 0])
    ));
}
