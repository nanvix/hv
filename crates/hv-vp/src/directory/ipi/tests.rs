// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use core::cell::Cell;
use hv_shootdown::partition::Kick;

use crate::apic::{Activity, Local, store};
use crate::directory::Directory;
use crate::directory::slot::tests::Frames;
use crate::directory::tests::{create, directory};

struct Kicks(Cell<u64>);

impl Kick for Kicks {
    fn kick(&self, cpu: usize) {
        self.0.set(self.0.get() | (1 << cpu));
    }
}

fn install(d: &Directory<u64, Frames>, p: u64, i: u8, activity: Activity, enabled: bool) {
    let slot = d.slot(p, i.into());
    let (lock, history) = slot.local();
    let mut l = Local::power_up(i.into());
    let base = l.vlapic.apic_base();
    if enabled {
        assert!(l.vlapic.set_apic_base(base | 0x400, 39));
        assert!(l.vlapic.wrmsr(0x80f, 0x1ff).is_some());
    } else {
        assert!(l.vlapic.set_apic_base(base & !0x800, 39));
    }
    l.activity = activity;
    store(lock, history, Some(l), vstd::prelude::Tracked::assume_new());
    slot.park(create(d, p, i.into()));
}

#[test]
fn broadcast_wakes_only_receipts_in_this_partition_and_kicks_only_remote_runners() {
    let d = directory();
    for (p, i, a, enabled) in [
        (1, 0, Activity::Active, true),
        (1, 1, Activity::Halted, false),
        (1, 56, Activity::Halted, true),
        (1, 63, Activity::Halted, true),
        (1, 64, Activity::Halted, true),
        (1, 255, Activity::WaitForSipi, true),
        (2, 63, Activity::Halted, true),
    ] {
        install(&d, p, i, a, enabled);
    }
    let sender = d.slot(1, 0);
    let remote = d.slot(1, 63);
    let s = sender.run(sender.hold(0).ok().unwrap(), 0);
    let r = remote.run(remote.hold(1).ok().unwrap(), 1);
    let kicks = Kicks(Cell::new(0));
    let (wake, _, _) = d.send_ipi(1, 0, 0, (2 << 18) | 0x400, true, &kicks);
    assert_eq!(kicks.0.get(), 1 << 1);
    let mut expected = [0; 32];
    expected[7] = 0x81;
    expected[8] = 0x01;
    expected[31] = 0x80;
    assert_eq!(wake.unwrap().0, expected);
    for (p, i, expected) in [
        (1, 0, true),
        (1, 1, false),
        (1, 63, true),
        (1, 255, true),
        (2, 63, false),
    ] {
        let hold = d.slot(p, i).local().0.acquire_read();
        assert_eq!(hold.borrow().local.as_ref().unwrap().nmi, expected);
        hold.release_read();
    }
    remote.park(r);
    sender.park(s);
}

#[test]
fn a_receiver_that_leaves_the_bus_after_selection_is_not_woken() {
    struct DisableNext<'a>(&'a Directory<u64, Frames>);

    impl Kick for DisableNext<'_> {
        fn kick(&self, cpu: usize) {
            assert_eq!(cpu, 1);
            let lock = self.0.slot(1, 2).local().0;
            let (mut cell, hold) = lock.acquire_write();
            let l = cell.local.as_mut().unwrap();
            assert!(l.vlapic.set_apic_base(0xfee0_0000, 39));
            hold.release_write(cell);
        }
    }

    let d = directory();
    install(&d, 1, 0, Activity::Active, true);
    install(&d, 1, 1, Activity::Active, true);
    install(&d, 1, 2, Activity::Halted, true);
    let remote = d.slot(1, 1);
    let r = remote.run(remote.hold(1).ok().unwrap(), 1);
    let (wake, _, _) = d.send_ipi(1, 0, 0, (3 << 18) | 0x400, true, &DisableNext(&d));
    assert!(wake.is_none());
    let hold = d.slot(1, 2).local().0.acquire_read();
    let l = hold.borrow().local.as_ref().unwrap();
    assert!(!l.vlapic.on_bus() && !l.nmi);
    hold.release_read();
    remote.park(r);
}
