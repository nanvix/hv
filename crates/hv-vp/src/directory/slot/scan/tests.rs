// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::VpRef;
use hv_vlapic::local::Pin::{Lint0, Lint1};
use vstd::prelude::*;

use crate::apic::history::LocalHistory;
use crate::apic::send::{Pend, Receipt};
use crate::apic::{Activity, Local, store};
use crate::directory::interrupt::Route;
use crate::directory::slot::tests::{Frames, frame};
use crate::directory::slot::{Claim, Received, Slot};
use crate::directory::tests::directory;

fn created(slot: &Slot<u64, Frames>) -> (Claim<u64, Frames>, Tracked<LocalHistory::mark>) {
    let (claim, mark, _) = slot.create(frame(), Tracked::assume_new()).ok().unwrap();
    (claim, mark)
}

verus! {

fn target() -> Ghost<VpRef> {
    Ghost(VpRef { partition: 1, index: 0 })
}

fn assert_at(slot: &Slot<u64, Frames>, route: Route, _mark: &Tracked<LocalHistory::mark>) -> Option<
    Receipt<Received>,
> {
    let tracked none: Option<LocalHistory::sealed> = None;
    slot.assert_at(target(), route, Tracked(_mark.borrow()), Tracked(&none)).0
}

} // verus!
fn on_side(slot: &Slot<u64, Frames>, f: impl FnOnce(&mut Local)) {
    let (mut cell, hold) = slot.local().0.acquire_write();
    f(cell.local.as_mut().unwrap());
    hold.release_write(cell);
}

#[test]
fn a_bus_hold_tells_a_missing_side_from_a_miss_a_named_drop_and_a_receipt() {
    let directory = directory();
    let slot = directory.slot(1, 0);
    let (claim, mark) = created(slot);
    let fixed = |dest| Route::Bus {
        dest,
        logical: true,
        pend: Pend::Fixed {
            vector: 0x41,
            level: true,
        },
    };
    assert!(assert_at(slot, fixed(1), &mark).is_none(), "no side");
    let (lock, history) = slot.local();
    let mut l = Local::power_up(0);
    assert!(l.vlapic.set_apic_base(0xfee0_0d00, 39));
    l.activity = Activity::Halted;
    store(lock, history, Some(l), Tracked::assume_new());
    slot.park(claim);
    let running = slot.run(slot.hold(0).ok().unwrap(), 1);
    assert!(matches!(
        assert_at(slot, fixed(2), &mark),
        Some(Receipt::NotNamed)
    ));
    let dropped = assert_at(slot, fixed(1), &mark).unwrap();
    assert!(matches!(dropped, Receipt::Dropped), "software-disabled");
    on_side(slot, |l| {
        assert_eq!(l.vlapic.rdmsr(0x822), Some(0));
        assert!(l.vlapic.wrmsr(0x80f, 0x1ff).is_some());
    });
    let took = assert_at(slot, fixed(1), &mark).unwrap();
    assert!(took.wakes(), "halted at receipt");
    assert!(matches!(
        took,
        Receipt::Taken(Received {
            runner: Some(1),
            ..
        })
    ));
    on_side(slot, |l| {
        assert_eq!(l.vlapic.rdmsr(0x822), Some(2), "IRR");
        assert_eq!(l.vlapic.rdmsr(0x81a), Some(2), "TMR: level");
    });
    slot.park(running);
}

#[test]
fn a_bus_nmi_needs_a_match_but_not_software_enable() {
    let directory = directory();
    let slot = directory.slot(1, 0);
    let (claim, mark) = created(slot);
    let (lock, history) = slot.local();
    let mut l = Local::power_up(0);
    l.activity = Activity::WaitForSipi;
    assert!(l.vlapic.set_apic_base(0xfee0_0100, 39));
    store(lock, history, Some(l), Tracked::assume_new());
    slot.park(claim);
    let nmi = Route::Bus {
        dest: 0,
        logical: false,
        pend: Pend::Nmi,
    };
    assert!(matches!(
        assert_at(slot, nmi, &mark),
        Some(Receipt::NotNamed)
    ));
    on_side(slot, |l| {
        assert!(!l.nmi, "off the bus");
        assert!(l.vlapic.set_apic_base(0xfee0_0900, 39));
    });
    let took = assert_at(slot, nmi, &mark).unwrap();
    assert!(
        !took.wakes(),
        "an NMI doesn't start a VP that waits for a SIPI"
    );
    assert!(matches!(
        took,
        Receipt::Taken(Received { runner: None, .. })
    ));
    on_side(slot, |l| assert!(l.nmi));
}

#[test]
fn a_pin_hold_matches_the_full_id_and_follows_the_pins_input() {
    let directory = directory();
    let slot = directory.slot(1, 0);
    let (claim, mark) = created(slot);
    let pulse = |dest, pin| assert_at(slot, Route::Pin { dest, pin }, &mark);
    assert!(pulse(0x107, Lint1).is_none(), "no side");
    let (lock, history) = slot.local();
    let mut l = Local::power_up(0x107);
    l.activity = Activity::Halted;
    store(lock, history, Some(l), Tracked::assume_new());
    slot.park(claim);
    for miss in [7, 0xff, u32::MAX.into(), 0x1_0000_0107] {
        assert!(matches!(pulse(miss, Lint1), Some(Receipt::NotNamed)));
    }
    assert!(
        matches!(pulse(0x107, Lint1), Some(Receipt::Dropped)),
        "masked"
    );
    on_side(slot, |l| assert!(l.vlapic.set_apic_base(0xfee0_0000, 39)));
    assert!(
        matches!(pulse(0x107, Lint0), Some(Receipt::Dropped)),
        "the PIC's input"
    );
    let took = pulse(0x107, Lint1).unwrap();
    assert!(took.wakes(), "the NMI input");
    on_side(slot, |l| assert!(l.nmi));
}
