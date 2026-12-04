// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::Vlapic;
use crate::registers::Effect;

#[test]
fn modes_choose_the_interface() {
    let mut v = Vlapic::power_up(5, true);
    assert_eq!(v.apic_base(), 0xfee0_0900);
    // xAPIC mode takes the page, not the MSRs.
    assert_eq!(v.rdmsr(0x802), None);
    assert_eq!(v.xapic_read(0x2), Some(5 << 24));
    assert_eq!(v.xapic_write(0x8, 0x20), Some(Effect::None));
    // x2APIC mode keeps the TPR and takes the MSRs, not the page.
    assert!(v.set_apic_base(0xfee0_0d00, 39));
    assert_eq!(v.rdmsr(0x802), Some(5));
    assert_eq!(v.rdmsr(0x808), Some(0x20));
    assert_eq!(v.wrmsr(0x808, 0x30), Some(Effect::None));
    assert_eq!(v.xapic_read(0x8), None);
    // Leaving x2APIC mode for xAPIC mode faults. Disabling the APIC resets every register but the
    // IDs, and only xAPIC mode follows the disabled state.
    assert!(!v.set_apic_base(0xfee0_0900, 39));
    assert!(v.set_apic_base(0xfee0_0100, 39));
    assert_eq!(v.rdmsr(0x802), None);
    assert!(!v.set_apic_base(0xfee0_0d00, 39));
    assert!(v.set_apic_base(0xfee0_0900, 39));
    assert_eq!(v.xapic_read(0x8), Some(0));
    assert_eq!(v.xapic_read(0x2), Some(5 << 24));
}

#[test]
fn reserved_bits_relocation_and_init() {
    let mut v = Vlapic::power_up(1, false);
    // Reserved bit 9, and an address bit at MAXPHYADDR.
    assert!(!v.set_apic_base(0xfee0_0a00, 39));
    assert!(!v.set_apic_base(1 << 39 | 0xfee0_0800, 39));
    // Moving the page keeps the registers; an INIT keeps the base and resets the rest.
    assert_eq!(v.xapic_write(0x8, 0x30), Some(Effect::None));
    assert!(v.set_apic_base(0xfed0_0800, 39));
    assert_eq!(v.xapic_read(0x8), Some(0x30));
    v.init();
    assert_eq!(v.xapic_read(0x8), Some(0));
    assert_eq!(v.apic_base(), 0xfed0_0800);
}

#[test]
fn tsc_deadline_timer() {
    let mut v = Vlapic::power_up(0, true);
    assert_eq!(v.xapic_write(0xf, 0x1ff), Some(Effect::None));
    // In one-shot mode, IA32_TSC_DEADLINE reads 0 and ignores writes.
    v.set_tsc_deadline(1000);
    assert_eq!(v.tsc_deadline(), 0);
    // In TSC-deadline mode with vector 40H, the timer arms, expires at its deadline, disarms, and
    // requests its vector.
    assert_eq!(v.xapic_write(0x32, 0x4_0040), Some(Effect::None));
    v.set_tsc_deadline(1000);
    assert_eq!((v.tsc_deadline(), v.armed_deadline()), (1000, Some(1000)));
    assert!(!v.expire(999));
    assert!(v.expire(1000));
    assert_eq!((v.tsc_deadline(), v.armed_deadline()), (0, None));
    assert_eq!(v.xapic_read(0x22), Some(1));
    // A change of timer mode disarms the timer.
    v.set_tsc_deadline(5);
    assert_eq!(v.xapic_write(0x32, 0x40), Some(Effect::None));
    assert_eq!(v.xapic_write(0x32, 0x4_0040), Some(Effect::None));
    assert_eq!(v.tsc_deadline(), 0);
    // A masked entry delivers nothing, and the timer still disarms.
    v.set_tsc_deadline(5);
    assert_eq!(v.xapic_write(0x32, 0x5_0041), Some(Effect::None));
    assert!(v.expire(10));
    assert_eq!(v.xapic_read(0x22), Some(1));
    assert_eq!(v.armed_deadline(), None);
}
