// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn the_features_are_hats_ia_pc_perf_opt_viommu_and_ht_range_ignore() {
    let none = Features {
        hats_levels: Some(4),
        ia_sup: false,
        pc_sup: false,
        perf_opt_sup: false,
        viommu_sup: false,
        ht_range_ignore: false,
    };
    assert_eq!(features(0, 0), none);
    let five = Features {
        hats_levels: Some(5),
        ia_sup: true,
        ht_range_ignore: true,
        ..none
    };
    assert_eq!(features(0x440, 0x800), five);
    assert_eq!(features(0x800, 0).hats_levels, Some(6));
    // HATS 11b is reserved.
    assert_eq!(features(0xc00, 0).hats_levels, None);
    assert!(features(1 << 45, 0).perf_opt_sup);
    assert!(features(1 << 55, 0).viommu_sup);
    // Performance counters come with a 512-KByte register window.
    assert_eq!(window(&features(0x200, 0)), 0x8_0000);
    assert_eq!(window(&none), MAPPED);
}

#[test]
fn turning_on_sets_the_enables_keeps_the_resets_and_clears_the_rest() {
    assert_eq!(CONTROL_ON & CONTROL_OFF, 0);
    // Coherent (bit 10) and BlkStopMrkEn (bit 41) reset to 1.
    let reset = (1u64 << 10) | (1 << 41);
    assert_eq!(control_on(reset), (1 << 41) | CONTROL_ON);
    // Device table segmentation, guest translation, and the event interrupt go off; the SMI
    // filter's enable (bit 22) and the invalidation time-out (bits 7:5) stay.
    let firmware = reset | (0b111 << 34) | (1 << 16) | (1 << 3) | (1 << 22) | (0b101 << 5);
    assert_eq!(
        control_on(firmware),
        (1 << 41) | (1 << 22) | (0b101 << 5) | CONTROL_ON
    );
    // The reserved bits 49 and 57 go off; CRW (bits 21:18), read-only, and SlfWBdis (bit 23)
    // stay as read.
    let unknown = reset | (1 << 49) | (1 << 57) | (0xf << 18) | (1 << 23);
    assert_eq!(
        control_on(unknown),
        (1 << 41) | (0xf << 18) | (1 << 23) | CONTROL_ON
    );
}

#[test]
fn the_bases_hold_the_frame_and_the_size() {
    assert_eq!(dev_tab(0x1234_5000), 0x1234_51ff);
    // 2^8 entries of 16 bytes: one 4-KByte page.
    assert_eq!(log_base(0x8000, 8), 0x0800_0000_0000_8000);
    assert_eq!(pointer(3), 3 * ENTRY);
    assert_eq!(index(pointer(0x7fff)), 0x7fff);
    assert_eq!(index(0xffff_ffff_ffff_ffff), 0x7fff);
}
