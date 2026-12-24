// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use crate::apic::{Activity, Local};

/// VP 3's APIC side, in x2APIC mode, software-enabled, with TPR 20H, vector 51H and an NMI pending,
/// in activity `activity`, with the latches `init` and `sipi`.
fn side(activity: Activity, init: bool, sipi: Option<u8>) -> Local {
    let mut l = Local::power_up(3);
    assert!(l.vlapic.set_apic_base(0xfee0_0c00, 39));
    assert!(l.vlapic.wrmsr(0x80f, 0x1ff).is_some());
    assert!(l.vlapic.wrmsr(0x808, 0x20).is_some());
    l.vlapic.assert_fixed(0x51, false);
    (l.nmi, l.init, l.sipi, l.activity) = (true, init, sipi, activity);
    l
}

#[test]
fn init_resets_the_vlapic_but_its_base_and_id_and_leaves_the_vp_waiting_for_a_sipi() {
    let mut l = side(Activity::Active, true, None);
    l.start_count();
    assert_eq!(l.apply_latches(), (true, None));
    assert_eq!((l.init, l.sipi, l.nmi), (false, None, false));
    assert_eq!(l.counts(), [0, 0], "the timer stops");
    assert_eq!(l.activity, Activity::WaitForSipi);
    assert_eq!(
        l.vlapic.apic_base(),
        0xfee0_0c00,
        "IA32_APIC_BASE stays, x2APIC mode with it"
    );
    assert_eq!(l.vlapic.rdmsr(0x802), Some(3), "the ID stays");
    assert_eq!(l.vlapic.rdmsr(0x808), Some(0), "TPR");
    assert_eq!(l.vlapic.rdmsr(0x80f), Some(0xff), "SVR: software-disabled");
    assert_eq!(
        l.vlapic.rdmsr(0x832),
        Some(0x1_0000),
        "the timer's entry, masked"
    );
    assert_eq!(l.vlapic.pending(), None, "no vector");
}

#[test]
fn a_sipi_starts_a_vp_that_init_left_or_that_waits_and_is_lost_on_one_that_runs() {
    let mut l = side(Activity::Halted, true, Some(0x9a));
    assert_eq!(l.apply_latches(), (true, Some(0x9a)));
    assert_eq!((l.activity, l.sipi), (Activity::Active, None));
    let mut l = side(Activity::WaitForSipi, false, Some(0x10));
    assert_eq!(l.apply_latches(), (false, Some(0x10)));
    assert_eq!((l.activity, l.sipi, l.nmi), (Activity::Active, None, true));
    let mut l = side(Activity::Active, false, Some(0x10));
    assert_eq!(l.apply_latches(), (false, None));
    assert_eq!((l.activity, l.sipi), (Activity::Active, None));
    assert_eq!(
        l.vlapic.pending(),
        Some(0x51),
        "a lost SIPI leaves the rest"
    );
}

#[test]
fn no_latch_changes_nothing() {
    let mut l = side(Activity::Halted, false, None);
    l.start_count();
    assert_eq!(l.apply_latches(), (false, None));
    assert_eq!((l.activity, l.nmi), (Activity::Halted, true));
    assert_eq!(l.counts(), [10, 10]);
    assert_eq!(l.vlapic.pending(), Some(0x51));
}
