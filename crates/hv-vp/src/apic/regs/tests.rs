// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::register::register_name as name;
use hv_vlapic::registers::Effect;
use vstd::prelude::{Ghost, Tracked};
use vstd::rwlock::RwLock;

use super::{Cached, Values, holds};
use crate::apic::history::LocalHistory;
use crate::apic::send::Entries;
use crate::apic::{Activity, Local, LocalCell, LocalPred};

const APIC_BASE: u32 = name::APIC_BASE.0;
const INITIAL_APIC_ID: u32 = name::INITIAL_APIC_ID.0;
const TSC_DEADLINE: u32 = name::TSC_DEADLINE.0;
const CR8: u32 = name::CR8.0;
const LATCHED: u32 = name::LATCHED_INIT_SIPI.0;
const ACTIVITY: u32 = name::INTERNAL_ACTIVITY_STATE.0;

#[test]
fn the_side_holds_six_registers() {
    for n in [
        APIC_BASE,
        INITIAL_APIC_ID,
        TSC_DEADLINE,
        CR8,
        LATCHED,
        ACTIVITY,
    ] {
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
        latched: 0,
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

/// VP `index`'s APIC side at power-up, with an INIT and a SIPI latched.
fn latched(index: u32) -> Local {
    let mut l = Local::power_up(index);
    l.init = true;
    l.sipi = Some(0x9a);
    l
}

#[test]
fn a_write_of_the_internal_activity_state_drops_the_latches() {
    // Active is the activity that the VP has already: the write still drops them.
    for (value, activity) in [
        (0, Activity::Active),
        (1, Activity::WaitForSipi),
        (2, Activity::Halted),
    ] {
        let mut l = latched(1);
        assert!(l.set_registers(&[(ACTIVITY, value)], 39));
        assert_eq!((l.activity, l.init, l.sipi), (activity, false, None));
    }
}

#[test]
fn the_latches_read_and_write_as_their_register() {
    for (init, sipi, value) in [
        (false, None, 0),
        (true, None, 1),
        (false, Some(0), 2),
        (false, Some(0x9a), 0x9a02),
        (true, Some(0xff), 0xff03),
    ] {
        let mut l = latched(1);
        assert_eq!(l.values().get(LATCHED), 0x9a03);
        // The write replaces both, alone or after one of the activity, and a later one of the
        // activity clears them.
        assert!(l.set_registers(&[(LATCHED, value)], 39));
        assert_eq!((l.init, l.sipi), (init, sipi));
        assert_eq!(l.values().get(LATCHED), value as u64);
        assert!(l.set_registers(&[(ACTIVITY, 2), (LATCHED, value)], 39));
        assert_eq!(l.values().get(LATCHED), value as u64);
        assert!(l.set_registers(&[(LATCHED, value), (ACTIVITY, 1)], 39));
        assert_eq!(l.values().get(LATCHED), 0);
    }
    // A reserved bit, or a vector without a SIPI, refuses the write.
    let mut l = latched(1);
    for value in [4, 0x80, 0x100, 0xff01, 0x1_0002, 1 << 127] {
        assert!(!l.set_registers(&[(ACTIVITY, 1), (LATCHED, value)], 39));
    }
    assert_eq!((l.init, l.sipi), (true, Some(0x9a)));
}

#[test]
fn writes_of_the_other_registers_keep_the_latches() {
    let mut l = latched(1);
    let entries = [
        (APIC_BASE, 0xfee0_0c00),
        (INITIAL_APIC_ID, 7),
        (TSC_DEADLINE, 0x1234),
        (CR8, 5),
        (name::RAX.0, 1),
    ];
    assert!(l.set_registers(&entries, 39));
    assert_eq!((l.init, l.sipi), (true, Some(0x9a)));
    let values = Values {
        apic_base: 0xfee0_0c00,
        initial_apic_id: 7,
        tsc_deadline: 0,
        cr8: 5,
        latched: 0x9a03,
        activity: 0,
    };
    assert_eq!(l.values(), values);
}

#[test]
fn a_refused_entry_writes_none() {
    let mut l = latched(1);
    // CR8 takes bits 3:0 only, after entries that the side takes.
    assert!(!l.set_registers(&[(ACTIVITY, 2), (CR8, 3), (CR8, 0x10)], 39));
    assert_eq!((l.init, l.sipi), (true, Some(0x9a)));
    assert_eq!(l.values(), latched(1).values());
    // The activity states are 0 to 2, and FFFF_FFFFh is the x2APIC broadcast, never an ID.
    assert!(!l.set_registers(&[(ACTIVITY, 4)], 39));
    assert!(!l.set_registers(&[(INITIAL_APIC_ID, 0xffff_ffff)], 39));
    assert!(!l.set_registers(&[(TSC_DEADLINE, 1 << 64)], 39));
    assert_eq!(l.values(), latched(1).values());
}

#[test]
fn entries_apply_in_their_order() {
    // From xAPIC mode, x2APIC mode and then the disabled state is a path that the SDM allows; the
    // disabled state and then x2APIC mode isn't.
    let mut l = Local::power_up(0);
    let (disabled, x2apic) = (0xfee0_0100, 0xfee0_0d00);
    assert!(!l.set_registers(&[(APIC_BASE, disabled), (APIC_BASE, x2apic)], 39));
    assert_eq!(l.values().apic_base, 0xfee0_0900);
    assert!(l.set_registers(&[(APIC_BASE, x2apic), (APIC_BASE, disabled)], 39));
    assert_eq!(l.values().apic_base, disabled as u64);
}

#[test]
fn a_deadline_arms_the_timer_only_in_tsc_deadline_mode() {
    let mut l = Local::power_up(0);
    // One-shot mode ignores it.
    assert!(l.set_registers(&[(TSC_DEADLINE, 1000)], 39));
    assert_eq!(l.vlapic.armed_deadline(), None);
    // TSC-deadline mode (LVT timer bits 18:17 = 10b) keeps it.
    assert_eq!(l.vlapic.xapic_write(0xf, 0x1ff), Some(Effect::None));
    assert_eq!(l.vlapic.xapic_write(0x32, 0x4_0040), Some(Effect::None));
    assert!(l.set_registers(&[(TSC_DEADLINE, 1000)], 39));
    assert_eq!(l.vlapic.armed_deadline(), Some(1000));
    // Disabling the APIC resets the LVT, which disarms the timer, and a deadline after it is
    // ignored.
    assert!(l.set_registers(&[(APIC_BASE, 0xfee0_0100), (TSC_DEADLINE, 2000)], 39));
    assert_eq!(l.vlapic.armed_deadline(), None);
}

#[test]
fn disabling_the_apic_clears_the_irr_and_keeps_the_pending_nmi() {
    let mut l = Local::power_up(0);
    assert_eq!(l.vlapic.xapic_write(0xf, 0x1ff), Some(Effect::None));
    l.vlapic.assert_fixed(0x40, false);
    l.nmi = true;
    assert!(l.set_registers(&[(APIC_BASE, 0xfee0_0100)], 39));
    let state = l.vlapic.state(l.nmi);
    // IRR bit 2 holds the NMI, and no other IRR bit is set.
    assert_eq!(state[21], 4);
    assert!(state[22..29].iter().all(|&w| w == 0));
}

#[test]
fn a_change_to_or_from_the_disabled_state_stops_the_count() {
    let mut l = Local::power_up(0);
    l.start_count();
    // It stays within xAPIC mode, and across the change to x2APIC mode.
    for (base, counts) in [
        (0xfee0_0900, [10, 10]),
        (0xfee0_0d00, [10, 10]),
        (0xfee0_0100, [0, 0]),
    ] {
        assert!(l.set_registers(&[(APIC_BASE, base)], 39));
        assert_eq!(l.counts(), counts, "{base:#x}");
    }
    let mut l = Local::power_up(0);
    assert!(l.set_registers(&[(APIC_BASE, 0xfee0_0100)], 39));
    l.start_count();
    assert!(l.set_registers(&[(APIC_BASE, 0xfee0_0900)], 39));
    assert_eq!(l.counts(), [0, 0]);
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

/// The port's hold that reads the side (`super::read`), with a mark and a seal that the tests don't
/// keep.
fn read(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
) -> (Option<(Values, u64, bool)>, Tracked<LocalHistory::history>) {
    super::read(lock, instance, Tracked::assume_new(), Tracked::assume_new())
}

/// The port's hold that writes the side (`super::write`), with a mark that the tests don't keep.
fn write(
    lock: &RwLock<LocalCell, LocalPred>,
    instance: Tracked<&LocalHistory::Instance>,
    entries: &[(u32, u128)],
    width: u64,
) -> (Option<(bool, Cached, bool)>, Tracked<Entries>) {
    super::write(
        lock,
        instance,
        entries,
        width,
        Tracked::assume_new(),
        Tracked::assume_new(),
    )
}

/// Sets the side's dirty bit, as a dispatch's hold or FinalizePartition's `store` leaves it.
fn make_dirty(lock: &RwLock<LocalCell, LocalPred>) {
    let (LocalCell { local, clock }, handle) = lock.acquire_write();
    let mut l = local.expect("an APIC side");
    l.dirty = true;
    handle.release_write(LocalCell {
        local: Some(l),
        clock,
    });
}

/// The side's dirty bit.
fn is_dirty(lock: &RwLock<LocalCell, LocalPred>) -> bool {
    let handle = lock.acquire_read();
    let dirty = handle.borrow().local.as_ref().expect("an APIC side").dirty;
    handle.release_read();
    dirty
}

#[test]
fn a_hold_reads_the_sides_registers() {
    let mut l = Local::power_up(2);
    l.activity = Activity::Halted;
    let (values, deadline, _) = read(&lock(Some(l)), Tracked::assume_new())
        .0
        .expect("an APIC side");
    assert_eq!(
        (values.initial_apic_id, values.activity, deadline),
        (2, 2, 0)
    );
    assert!(read(&lock(None), Tracked::assume_new()).0.is_none());
}

#[test]
fn a_hold_writes_every_entry_or_none() {
    let lock = lock(Some(latched(2)));
    let write_to = |entries: &[(u32, u128)]| {
        write(&lock, Tracked::assume_new(), entries, 39)
            .0
            .map(|(ok, (_, cr8), _)| (ok, cr8))
    };
    let read_from = || {
        read(&lock, Tracked::assume_new())
            .0
            .expect("an APIC side")
            .0
    };
    // The hold returns CR8, the TPR's class, as it leaves the side, and leaves the side clean, as
    // the port's holds all do, even when it refuses the write.
    make_dirty(&lock);
    assert_eq!(write_to(&[(CR8, 4), (ACTIVITY, 3)]), Some((false, 0)));
    assert!(!is_dirty(&lock));
    assert_eq!((read_from().cr8, read_from().activity), (0, 0));
    make_dirty(&lock);
    assert_eq!(write_to(&[(CR8, 4), (ACTIVITY, 2)]), Some((true, 4)));
    // The write drops the latches.
    let handle = lock.acquire_read();
    let l = handle.borrow().local.as_ref().expect("an APIC side");
    assert_eq!((l.init, l.sipi, l.dirty), (false, None, false));
    handle.release_read();
    assert_eq!((read_from().cr8, read_from().activity), (4, 2));
    assert_eq!(
        write(&self::lock(None), Tracked::assume_new(), &[(CR8, 1)], 39).0,
        None
    );
}
