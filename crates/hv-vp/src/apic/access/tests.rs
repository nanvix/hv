// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_vlapic::registers::Effect;
use hv_vlapic::vlapic::Vlapic;

use super::{Access, IA32_APIC_BASE, IA32_TSC_DEADLINE, Outcome, serve};

/// A VP's vLAPIC at power-up, then in x2APIC mode, software-enabled.
fn x2apic(index: u32) -> Vlapic {
    let mut v = Vlapic::power_up(index, index == 0);
    let base = v.apic_base() | 0x400;
    assert_eq!(
        serve(&mut v, Access::Write(IA32_APIC_BASE), base, 39),
        Outcome::Written(Effect::None)
    );
    assert_eq!(
        serve(&mut v, Access::Write(0x80f), 0x1ff, 39),
        Outcome::Written(Effect::None)
    );
    v
}

#[test]
fn the_x2apic_registers_fault_outside_x2apic_mode() {
    let mut v = Vlapic::power_up(3, false);
    assert_eq!(
        serve(&mut v, Access::Read(IA32_APIC_BASE), 0, 39),
        Outcome::Read(0xfee0_0800)
    );
    assert_eq!(serve(&mut v, Access::Read(0x802), 0, 39), Outcome::Fault);
    assert_eq!(
        serve(&mut v, Access::Write(0x808), 0x20, 39),
        Outcome::Fault
    );
    // In x2APIC mode, the ID register reads the x2APIC ID.
    let mut v = x2apic(3);
    assert_eq!(serve(&mut v, Access::Read(0x802), 0, 39), Outcome::Read(3));
}

#[test]
fn ia32_apic_base_faults_where_the_sdm_says() {
    let mut v = Vlapic::power_up(0, true);
    // A reserved bit above MAXPHYADDR, and a change from xAPIC mode straight to the invalid mode.
    assert_eq!(
        serve(
            &mut v,
            Access::Write(IA32_APIC_BASE),
            0xfee0_0900 | 1 << 40,
            39
        ),
        Outcome::Fault
    );
    assert_eq!(
        serve(&mut v, Access::Write(IA32_APIC_BASE), 0xfee0_0500, 39),
        Outcome::Fault
    );
    assert_eq!(v.apic_base(), 0xfee0_0900);
}

#[test]
fn cr8_is_the_tpr_class_whatever_the_mode() {
    let mut v = Vlapic::power_up(0, true);
    assert_eq!(serve(&mut v, Access::Cr8Write, 0x10, 39), Outcome::Fault);
    assert_eq!(
        serve(&mut v, Access::Cr8Write, 0x5, 39),
        Outcome::Written(Effect::None)
    );
    assert_eq!(serve(&mut v, Access::Cr8Read, 0, 39), Outcome::Read(5));
    let mut v = x2apic(1);
    assert_eq!(
        serve(&mut v, Access::Write(0x808), 0x90, 39),
        Outcome::Written(Effect::None)
    );
    assert_eq!(serve(&mut v, Access::Cr8Read, 0, 39), Outcome::Read(9));
}

#[test]
fn ia32_tsc_deadline_arms_only_in_tsc_deadline_mode() {
    let mut v = x2apic(0);
    // The LVT timer entry's mode is one-shot at power-up, which ignores the write.
    assert_eq!(
        serve(&mut v, Access::Write(IA32_TSC_DEADLINE), 1000, 39),
        Outcome::Written(Effect::None)
    );
    assert_eq!(
        serve(&mut v, Access::Read(IA32_TSC_DEADLINE), 0, 39),
        Outcome::Read(0)
    );
    // TSC-deadline mode (bits 18:17 = 10b), with vector 30H, arms it.
    assert_eq!(
        serve(&mut v, Access::Write(0x832), 0x4_0030, 39),
        Outcome::Written(Effect::None)
    );
    assert_eq!(
        serve(&mut v, Access::Write(IA32_TSC_DEADLINE), 1000, 39),
        Outcome::Written(Effect::None)
    );
    assert_eq!(
        serve(&mut v, Access::Read(IA32_TSC_DEADLINE), 0, 39),
        Outcome::Read(1000)
    );
}

#[test]
fn a_level_triggered_eoi_is_broadcast() {
    let mut v = x2apic(0);
    v.assert_fixed(0x51, true);
    v.assert_fixed(0x40, false);
    v.dispatch(0x51);
    assert_eq!(
        serve(&mut v, Access::Write(0x80b), 0, 39),
        Outcome::Written(Effect::EoiBroadcast(0x51))
    );
    v.dispatch(0x40);
    assert_eq!(
        serve(&mut v, Access::Write(0x80b), 0, 39),
        Outcome::Written(Effect::None)
    );
}
