// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_shootdown::partition::Kick;
use hv_vlapic::local::Pin::{Lint0, Lint1};

use super::Fixed;
use crate::apic::{Activity, Local, store};
use crate::directory::slot::tests::Frames;
use crate::directory::tests::{create, directory};
use crate::directory::{Directory, Phase};

fn install(d: &Directory<u64, Frames>, p: u64, i: u8, activity: Activity, enabled: bool) {
    let mut l = Local::power_up(i.into());
    assert!(l.vlapic.set_apic_base(l.vlapic.apic_base() | 0x400, 39));
    if enabled {
        assert!(l.vlapic.wrmsr(0x80f, 0x1ff).is_some());
    }
    l.activity = activity;
    install_local(d, p, i, l);
}

fn install_local(d: &Directory<u64, Frames>, p: u64, i: u8, l: Local) {
    let slot = d.slot(p, i.into());
    let (lock, history) = slot.local();
    store(lock, history, Some(l), vstd::prelude::Tracked::assume_new());
    slot.park(create(d, p, i.into()));
}

struct OnKick<F>(F);

impl<F: Fn(usize)> Kick for OnKick<F> {
    fn kick(&self, cpu: usize) {
        (self.0)(cpu);
    }
}

#[test]
fn a_named_drop_is_not_an_empty_destination_even_without_a_wake() {
    let d = directory();
    d.set_phase(1, Phase::Finalized);
    install(&d, 1, 7, Activity::Halted, false);
    let no_kick = OnKick(|_| panic!("no receiver took the vector"));
    let q = Fixed {
        dest: 1 << 7,
        logical: true,
        vector: 0x41,
        level: true,
    };
    let (miss, _) = d.deliver_fixed(1, 0, Fixed { dest: 1, ..q }, &no_kick);
    assert_eq!(d.empty_destinations(1), 1);
    let (drop, _) = d.deliver_fixed(1, 0, q, &no_kick);
    assert_eq!(d.empty_destinations(1), 1);
    assert!(miss.empty_destination);
    assert!(!drop.empty_destination);
    assert_eq!(miss.wake.0, [0; 32]);
    assert_eq!(drop.wake, miss.wake);
}

#[test]
fn fixed_delivery_uses_each_receivers_own_hold_in_index_order() {
    let d = directory();
    d.set_phase(1, Phase::Finalized);
    for (p, i, a) in [
        (1, 7, Activity::Active),
        (1, 8, Activity::Halted),
        (1, 9, Activity::WaitForSipi),
        (1, 255, Activity::Halted),
        (2, 255, Activity::Halted),
    ] {
        install(&d, p, i, a, true);
    }
    let first = d.slot(1, 7);
    let running = first.run(first.hold(1).ok().unwrap(), 1);
    let kick = OnKick(|cpu| {
        assert_eq!(cpu, 1);
        // Change both an already visited VP and the next one between their holds.
        for i in [7, 8] {
            let (mut cell, h) = d.slot(1, i).local().0.acquire_write();
            let l = cell.local.as_mut().unwrap();
            if i == 7 {
                l.activity = Activity::Halted;
            } else {
                assert!(l.vlapic.wrmsr(0x80f, 0xff).is_some());
            }
            h.release_write(cell);
        }
    });
    let q = Fixed {
        dest: u32::MAX.into(),
        logical: false,
        vector: 0x41,
        level: true,
    };
    let (out, _) = d.deliver_fixed(1, 0, q, &kick);
    first.park(running);
    let mut wake = [0; 32];
    wake[31] = 0x80;
    assert_eq!(out.wake.0, wake);
    assert!(!out.empty_destination);
    for (p, i, expected) in [(1, 7, 2), (1, 8, 0), (1, 9, 2), (1, 255, 2), (2, 255, 0)] {
        let (mut cell, h) = d.slot(p, i).local().0.acquire_write();
        let l = cell.local.as_mut().unwrap();
        assert_eq!(l.vlapic.rdmsr(0x822), Some(expected), "IRR");
        assert_eq!(l.vlapic.rdmsr(0x81a), Some(expected), "TMR");
        h.release_write(cell);
    }
}

#[test]
fn lowest_stops_at_the_first_enabled_match_even_if_it_does_not_wake() {
    let d = directory();
    d.set_phase(1, Phase::Finalized);
    for (i, activity, enabled) in [
        (6, Activity::Halted, true),
        (7, Activity::Halted, false),
        (8, Activity::Active, true),
        (9, Activity::Halted, true),
    ] {
        install(&d, 1, i, activity, enabled);
    }
    let q = Fixed {
        dest: (1 << 7) | (1 << 8) | (1 << 9),
        logical: true,
        vector: 0x41,
        level: true,
    };
    let winner = d.slot(1, 8);
    let running = winner.run(winner.hold(1).ok().unwrap(), 1);
    let kicks = core::cell::Cell::new(0);
    let kick = OnKick(|cpu| {
        assert_eq!(cpu, 1);
        kicks.set(kicks.get() + 1);
    });
    for cpu in [0, 1] {
        let (out, _) = d.deliver_lowest(1, cpu, q, &kick);
        assert!(!out.empty_destination);
        assert_eq!(out.wake.0, [0; 32]);
    }
    winner.park(running);
    assert_eq!(kicks.get(), 1, "kick only the remote runner");
    for (i, expected) in [(6, 0), (7, 0), (8, 2), (9, 0)] {
        let (mut cell, h) = d.slot(1, i).local().0.acquire_write();
        let l = cell.local.as_mut().unwrap();
        assert_eq!(l.vlapic.rdmsr(0x822), Some(expected), "IRR for VP {i}");
        assert_eq!(l.vlapic.rdmsr(0x81a), Some(expected), "TMR for VP {i}");
        h.release_write(cell);
    }
}

#[test]
fn lowest_distinguishes_a_miss_a_disabled_fallback_and_a_halted_winner() {
    let d = directory();
    d.set_phase(1, Phase::Finalized);
    install(&d, 1, 1, Activity::Halted, false);
    install(&d, 1, 3, Activity::Halted, false);
    install(&d, 1, 255, Activity::Halted, true);
    let no_kick = OnKick(|_| panic!("no remote runner"));
    let q = Fixed {
        dest: 1 << 2,
        logical: true,
        vector: 0x40,
        level: false,
    };
    let (miss, _) = d.deliver_lowest(1, 0, q, &no_kick);
    assert!(miss.empty_destination);
    assert_eq!(miss.wake.0, [0; 32]);
    let (drop, _) = d.deliver_lowest(1, 0, Fixed { dest: 0b1010, ..q }, &no_kick);
    assert!(!drop.empty_destination);
    assert_eq!(drop.wake, miss.wake);
    let all = Fixed {
        dest: u32::MAX.into(),
        logical: false,
        ..q
    };
    let mut wake = [0; 32];
    wake[31] = 0x80;
    for _ in 0..2 {
        let (out, _) = d.deliver_lowest(1, 0, all, &no_kick);
        assert!(!out.empty_destination);
        assert_eq!(out.wake.0, wake, "the last VP takes even a repeated vector");
    }
    assert_eq!(d.empty_destinations(1), 1);
}

#[test]
fn pin_scans_match_the_full_id_off_the_bus_and_do_not_count_a_pic_drop() {
    let d = directory();
    for p in [1, 2] {
        d.set_phase(p, Phase::Finalized);
        let mut l = Local::power_up(0x107);
        l.activity = Activity::WaitForSipi;
        assert!(l.vlapic.set_apic_base(0xfee0_0000, 39));
        install_local(&d, p, 7, l);
    }
    let slot = d.slot(1, 7);
    let running = slot.run(slot.hold(1).ok().unwrap(), 1);
    let no_kick = OnKick(|_| panic!("no remote receiver took the pulse"));
    for miss in [7, 0x1_0000_0107] {
        let (out, _) = d.deliver_pin(1, 0, miss, Lint1, &no_kick);
        assert!(out.empty_destination);
        assert_eq!(out.wake.0, [0; 32]);
    }
    let (pic, _) = d.deliver_pin(1, 0, 0x107, Lint0, &no_kick);
    assert!(!pic.empty_destination);
    assert_eq!(pic.wake.0, [0; 32]);
    let (nmi, _) = d.deliver_pin(1, 1, 0x107, Lint1, &no_kick);
    assert!(!nmi.empty_destination);
    assert_eq!(
        nmi.wake.0, [0; 32],
        "an NMI does not start a VP waiting for SIPI"
    );
    slot.park(running);
    assert_eq!(d.empty_destinations(1), 2);
    assert_eq!(d.empty_destinations(2), 0);
    for p in [1, 2] {
        let h = d.slot(p, 7).local().0.acquire_read();
        assert_eq!(h.borrow().local.as_ref().unwrap().nmi, p == 1);
        h.release_read();
    }
}

#[test]
fn repeated_fixed_pin_pulses_use_activity_at_receipt_and_kick_after_release() {
    let d = directory();
    d.set_phase(1, Phase::Finalized);
    install(&d, 1, 255, Activity::Halted, true);
    let slot = d.slot(1, 255);
    let lock = slot.local().0;
    let (mut cell, h) = lock.acquire_write();
    assert!(
        cell.local
            .as_mut()
            .unwrap()
            .vlapic
            .wrmsr(0x835, 0x41)
            .is_some()
    );
    h.release_write(cell);
    let running = slot.run(slot.hold(1).ok().unwrap(), 1);
    let kicks = core::cell::Cell::new(0);
    let kick = OnKick(|cpu| {
        assert_eq!(cpu, 1);
        kicks.set(kicks.get() + 1);
        let (mut cell, h) = lock.acquire_write();
        let l = cell.local.as_mut().unwrap();
        assert_eq!(l.vlapic.rdmsr(0x822), Some(2), "the LVT vector pends");
        if kicks.get() == 2 {
            l.activity = Activity::Active;
        }
        h.release_write(cell);
    });
    for last_byte in [0x80, 0x80, 0] {
        let (out, _) = d.deliver_pin(1, 0, 255, Lint0, &kick);
        let mut wake = [0; 32];
        wake[31] = last_byte;
        assert_eq!(out.wake.0, wake);
        assert!(!out.empty_destination);
    }
    slot.park(running);
    assert_eq!(kicks.get(), 3, "an active receiver is still kicked");
    assert_eq!(d.empty_destinations(1), 0);
}

#[test]
fn a_bus_nmi_needs_a_destination_match_but_not_software_enablement() {
    let d = directory();
    d.set_phase(1, Phase::Finalized);
    for (p, i, activity) in [
        (1, 7, Activity::Halted),
        (1, 8, Activity::WaitForSipi),
        (1, 9, Activity::Halted),
        (1, 10, Activity::Halted),
        (2, 7, Activity::Halted),
    ] {
        install(&d, p, i, activity, false);
    }
    let (mut cell, h) = d.slot(1, 9).local().0.acquire_write();
    assert!(
        cell.local
            .as_mut()
            .unwrap()
            .vlapic
            .set_apic_base(0xfee0_0000, 39)
    );
    h.release_write(cell);
    let (miss, _) = d.deliver_nmi(1, 0, 9, false, &OnKick(|_| panic!("off the APIC bus")));
    assert!(miss.empty_destination);
    assert_eq!(miss.wake.0, [0; 32]);

    let slot = d.slot(1, 8);
    let running = slot.run(slot.hold(1).ok().unwrap(), 1);
    let kicks = core::cell::Cell::new(0);
    let kick = OnKick(|cpu| {
        assert_eq!(cpu, 1);
        kicks.set(kicks.get() + 1);
    });
    let dest = (1 << 7) | (1 << 8) | (1 << 9);
    let mut wake = [0; 32];
    wake[0] = 0x80;
    for _ in 0..2 {
        let (out, _) = d.deliver_nmi(1, 0, dest, true, &kick);
        assert!(!out.empty_destination);
        assert_eq!(
            out.wake.0, wake,
            "only the named halted VP wakes, even on a repeat"
        );
    }
    slot.park(running);
    assert_eq!(kicks.get(), 2);
    assert_eq!(d.empty_destinations(1), 1);
    for (p, i, nmi) in [
        (1, 7, true),
        (1, 8, true),
        (1, 9, false),
        (1, 10, false),
        (2, 7, false),
    ] {
        let h = d.slot(p, i).local().0.acquire_read();
        assert_eq!(h.borrow().local.as_ref().unwrap().nmi, nmi);
        h.release_read();
    }
}
