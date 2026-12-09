// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::register::register_name as name;
use hv_vlapic::registers::Effect;
use vstd::prelude::{Ghost, Tracked};
use vstd::rwlock::RwLock;

use super::{Values, holds, read};
use crate::apic::{Activity, Local, LocalCell, LocalPred};

const APIC_BASE: u32 = name::APIC_BASE.0;
const INITIAL_APIC_ID: u32 = name::INITIAL_APIC_ID.0;
const TSC_DEADLINE: u32 = name::TSC_DEADLINE.0;
const CR8: u32 = name::CR8.0;
const ACTIVITY: u32 = name::INTERNAL_ACTIVITY_STATE.0;

#[test]
fn the_side_holds_five_registers() {
    for n in [APIC_BASE, INITIAL_APIC_ID, TSC_DEADLINE, CR8, ACTIVITY] {
        assert!(holds(n));
    }
    // CR0, the TSC, and the pending interruption are the record's.
    for n in [name::CR0.0, name::TSC.0, name::PENDING_INTERRUPTION.0] {
        assert!(!holds(n));
    }
}

#[test]
fn a_new_vps_side_reads_its_power_up_values() {
    let values = Values {
        apic_base: 0xfee0_0800,
        initial_apic_id: 3,
        tsc_deadline: 0,
        cr8: 0,
        activity: 0,
    };
    assert_eq!(Local::power_up(3).values(), values);
    assert_eq!(Local::power_up(0).values().apic_base, 0xfee0_0900);
}

#[test]
fn the_reads_follow_the_side() {
    let mut l = Local::power_up(3);
    assert!(l.vlapic.set_apic_base(0xfee0_0c00, 39));
    assert!(l.vlapic.set_cr8(9));
    l.vlapic.set_id(0x1234);
    let values = l.values();
    assert_eq!(values.get(APIC_BASE), 0xfee0_0c00);
    assert_eq!(values.get(CR8), 9);
    assert_eq!(values.get(INITIAL_APIC_ID), 0x1234);
    // The activity reads as the internal activity state.
    for (activity, value) in [
        (Activity::Active, 0),
        (Activity::WaitForSipi, 1),
        (Activity::Halted, 2),
    ] {
        l.activity = activity;
        assert_eq!(l.values().get(ACTIVITY), value);
    }
}

#[test]
fn ia32_tsc_deadline_reads_the_deadline_only_in_tsc_deadline_mode() {
    let mut l = Local::power_up(0);
    assert_eq!(l.vlapic.xapic_write(0xf, 0x1ff), Some(Effect::None));
    assert_eq!(l.vlapic.xapic_write(0x32, 0x4_0040), Some(Effect::None));
    l.vlapic.set_tsc_deadline(1000);
    assert_eq!(l.values().get(TSC_DEADLINE), 1000);
    // In one-shot mode, the timer disarms and the register reads 0.
    assert_eq!(l.vlapic.xapic_write(0x32, 0x40), Some(Effect::None));
    assert_eq!(l.values().get(TSC_DEADLINE), 0);
}

/// A slot's lock that holds `local`.
fn lock(local: Option<Local>) -> RwLock<LocalCell, LocalPred> {
    RwLock::new(
        LocalCell {
            local,
            clock: Tracked::assume_new(),
        },
        Ghost::assume_new(),
    )
}

#[test]
fn a_hold_reads_the_sides_registers() {
    let mut l = Local::power_up(2);
    l.activity = Activity::Halted;
    let values = read(&lock(Some(l)), Tracked::assume_new())
        .0
        .expect("an APIC side");
    assert_eq!((values.initial_apic_id, values.activity), (2, 2));
    assert!(read(&lock(None), Tracked::assume_new()).0.is_none());
}
