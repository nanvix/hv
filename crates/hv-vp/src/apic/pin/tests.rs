// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_vlapic::local::Pin::{self, Lint0, Lint1};
use vstd::prelude::Ghost;

use crate::apic::{Activity, Local};

fn pulse(l: &mut Local, pin: Pin) -> Option<Activity> {
    l.pulse(pin, Ghost::assume_new()).0
}

#[test]
fn a_fixed_pulse_reports_receipt_even_if_the_vector_already_pends() {
    let mut l = Local::power_up(0);
    l.activity = Activity::Halted;
    assert!(l.vlapic.xapic_write(0xf, 0x1ff).is_some());
    assert!(l.vlapic.xapic_write(0x35, 0x8041).is_some());
    assert!(l.vlapic.xapic_write(0x36, 0x8041).is_some());
    assert_eq!(pulse(&mut l, Lint0), Some(Activity::Halted));
    let pending = l.vlapic.state(false);
    assert_eq!(pulse(&mut l, Lint0), Some(Activity::Halted));
    assert_eq!(l.vlapic.state(false), pending);
    assert_eq!(l.vlapic.xapic_read(0x1a), Some(2));
    assert_eq!(pulse(&mut l, Lint1), Some(Activity::Halted));
    assert_eq!(l.vlapic.xapic_read(0x1a), Some(0));
    assert!(l.vlapic.xapic_write(0xf, 0xff).is_some());
    let disabled = l.vlapic.state(false);
    assert_eq!(pulse(&mut l, Lint0), None);
    assert_eq!(l.vlapic.state(false), disabled);
}

#[test]
fn an_illegal_fixed_vector_is_an_error_not_an_nmi_or_a_drop() {
    let mut l = Local::power_up(0);
    assert!(l.vlapic.xapic_write(0xf, 0x1ff).is_some());
    assert!(l.vlapic.xapic_write(0x35, 2).is_some());
    assert!(l.vlapic.xapic_write(0x37, 0xfe).is_some());
    assert_eq!(pulse(&mut l, Lint0), Some(Activity::Active));
    assert!(!l.nmi);
    assert_eq!(l.vlapic.pending(), Some(0xfe));
}

#[test]
fn a_pin_init_discards_the_older_sipi_without_applying_the_init() {
    let mut l = Local::power_up(0);
    l.activity = Activity::Halted;
    l.sipi = Some(8);
    assert!(l.vlapic.xapic_write(0xf, 0x1ff).is_some());
    assert!(l.vlapic.xapic_write(0x36, 0x500).is_some());
    assert_eq!(pulse(&mut l, Lint1), Some(Activity::Halted));
    assert!(l.init);
    assert_eq!(l.sipi, None);
    assert_eq!(l.activity, Activity::Halted);
    assert_eq!(l.apply_latches(), (true, None));
    assert_eq!(l.activity, Activity::WaitForSipi);
}

#[test]
fn a_disabled_lint1_still_pends_an_nmi_but_smi_and_extint_do_not_wake() {
    let mut l = Local::power_up(0);
    l.activity = Activity::WaitForSipi;
    assert!(l.vlapic.xapic_write(0xf, 0x1ff).is_some());
    for entry in [0x1_0400, 0x600, 0x200, 0x700] {
        assert!(l.vlapic.xapic_write(0x35, entry).is_some());
        assert_eq!(pulse(&mut l, Lint0), None);
    }
    assert!(l.vlapic.set_apic_base(0xfee0_0100, 39));
    assert_eq!(pulse(&mut l, Lint0), None);
    assert!(!l.nmi);
    assert_eq!(pulse(&mut l, Lint1), Some(Activity::WaitForSipi));
    assert!(l.nmi);
    assert_eq!(l.activity, Activity::WaitForSipi);
}
