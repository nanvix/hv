// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_shootdown::partition::Kick;

use super::Fixed;
use crate::apic::{Activity, Local, store};
use crate::directory::slot::tests::Frames;
use crate::directory::tests::{create, directory};
use crate::directory::{Directory, Phase};

fn install(d: &Directory<u64, Frames>, p: u64, i: u8, activity: Activity, enabled: bool) {
    let slot = d.slot(p, i.into());
    let (lock, history) = slot.local();
    let mut l = Local::power_up(i.into());
    assert!(l.vlapic.set_apic_base(l.vlapic.apic_base() | 0x400, 39));
    if enabled {
        assert!(l.vlapic.wrmsr(0x80f, 0x1ff).is_some());
    }
    l.activity = activity;
    store(lock, history, Some(l));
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
    let (drop, _) = d.deliver_fixed(1, 0, q, &no_kick);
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
