// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::alloc::{Layout, alloc_zeroed};

use super::super::Records;
use super::*;
use crate::apic::{Local, store};

/// Test records: a `u64` at the start of each frame, which hv reaches at the frame's address.
pub struct Frames;

impl Records<u64> for Frames {
    fn exec_page<T>(frame: u64) -> *mut T {
        frame as *mut T
    }

    unsafe fn take<T>(_: u64) -> Tracked<PointsTo<T>> {
        Tracked::assume_new()
    }
}

/// The events asserted for a slot's VP (`Slot::snapshot`), whose seal plain builds erase.
trait Asserted {
    fn events(&self) -> Events;
}

impl<R, M: Records<R>> Asserted for Slot<R, M> {
    fn events(&self) -> Events {
        self.snapshot(Tracked::assume_new(), Tracked::assume_new())
            .0
    }
}

/// A zeroed frame, which the test leaks.
pub fn frame() -> u64 {
    let layout = Layout::from_size_align(4096, 4096).unwrap();
    // SAFETY: the layout has a nonzero size.
    let frame = unsafe { alloc_zeroed(layout) } as u64;
    assert!(frame != 0 && frame & !FRAME == 0);
    frame
}

fn create(slot: &Slot<u64, Frames>, frame: u64) -> Claim<u64, Frames> {
    create_marked(slot, frame).0
}

fn create_marked(slot: &Slot<u64, Frames>, frame: u64) -> Created<u64, Frames> {
    slot.create(frame, Tracked::assume_new()).ok().unwrap()
}

#[test]
fn new_slots_are_empty() {
    let s = slots::<u64, Frames>(3, Ghost::assume_new(), Ghost::assume_new());
    assert_eq!(s.len(), 3);
    assert!(
        s.iter()
            .all(|slot| slot.hold(0).err() == Some(Observed::Empty))
    );
}

#[test]
fn a_vp_in_setup_belongs_to_its_creator_until_it_parks_it() {
    let s = slots::<u64, Frames>(1, Ghost::assume_new(), Ghost::assume_new());
    let mut vp = create(&s[0], frame());
    *vp.get_mut() = 42;
    assert_eq!(s[0].hold(0).err(), Some(Observed::Setup));
    let again = s[0].create(frame(), Tracked::assume_new());
    assert!(again.is_err(), "a slot holds one VP");
    s[0].park(vp);
    let mut held = s[0].hold(0).ok().unwrap();
    assert_eq!(*held.get_mut(), 42);
    s[0].park(held);
}

#[test]
fn a_running_vp_is_refused_until_its_cpu_parks_it() {
    let s = slots::<u64, Frames>(2, Ghost::assume_new(), Ghost::assume_new());
    s[0].park(create(&s[0], frame()));
    let running = s[0].run(s[0].hold(0).ok().unwrap(), 5);
    assert_eq!(s[0].hold(0).err(), Some(Observed::Running { cpu: 5 }));
    assert_eq!(s[1].hold(0).err(), Some(Observed::Empty));
    s[0].park(running);
    s[0].park(s[0].run(s[0].hold(0).ok().unwrap(), MAX_CPUS - 1));
    assert!(s[0].hold(0).is_ok(), "a parked VP may run on any CPU");
}

#[test]
fn a_shut_down_vp_comes_back_only_to_its_tokens_holder() {
    let s = slots::<u64, Frames>(1, Ghost::assume_new(), Ghost::assume_new());
    s[0].park(create(&s[0], frame()));
    let mut vp = s[0].hold(0).ok().unwrap();
    *vp.get_mut() = 7;
    let token = s[0].park_shut(vp, Tracked::assume_new());
    assert_eq!(
        s[0].hold(0).err(),
        Some(Observed::Shutdown),
        "no hold without the token"
    );
    let mut held = s[0].hold_shut(token);
    assert_eq!(*held.get_mut(), 7, "the record that it parked");
    s[0].park(held);
    assert!(s[0].hold(0).is_ok(), "parked idle, it's anyone's again");
}

#[test]
fn a_caller_waits_for_a_vp_that_its_own_cpu_seems_to_run() {
    let s = slots::<u64, Frames>(1, Ghost::assume_new(), Ghost::assume_new());
    s[0].park(create(&s[0], frame()));
    let running = s[0].run(s[0].hold(0).ok().unwrap(), 3);
    std::thread::scope(|scope| {
        let waiter = scope.spawn(|| s[0].hold(3).map(|held| s[0].park(held)));
        std::thread::sleep(std::time::Duration::from_millis(50));
        assert!(
            !waiter.is_finished(),
            "hold doesn't report the caller's CPU"
        );
        s[0].park(running);
        assert!(waiter.join().unwrap().is_ok());
    });
}

#[test]
fn a_new_vp_counts_its_dispatches_from_zero() {
    let s = slots::<u64, Frames>(1, Ghost::assume_new(), Ghost::assume_new());
    let zero = Stats {
        dispatches: 0,
        vmm_exits: 0,
        interrupted: 0,
        hv_exits: 0,
    };
    s[0].park(create(&s[0], frame()));
    s[0].count(true, 64);
    s[0].count(false, 1);
    let counted = Stats {
        dispatches: 2,
        vmm_exits: 1,
        interrupted: 1,
        hv_exits: 65,
    };
    assert_eq!(s[0].stats(), counted);
    s[0].discard(
        s[0].hold(0).ok().unwrap(),
        Tracked::assume_new(),
        Tracked::assume_new(),
    );
    s[0].park(create(&s[0], frame()));
    assert_eq!(s[0].stats(), zero);
}

#[test]
fn asserted_events_wait_whatever_the_vp_does_until_a_dispatch_takes_them() {
    let s = slots::<u64, Frames>(1, Ghost::assume_new(), Ghost::assume_new());
    let none = Events {
        nmi: false,
        interrupt: None,
    };
    s[0].park(create(&s[0], frame()));
    assert_eq!(s[0].events(), none);
    let running = s[0].run(s[0].hold(0).ok().unwrap(), 1);
    for vector in [0x20, 0xff, 0x41, 0x00] {
        s[0].assert(vector, Tracked::assume_new());
    }
    s[0].assert(2, Tracked::assume_new());
    let all = Events {
        nmi: true,
        interrupt: Some(0xff),
    };
    assert_eq!(s[0].events(), all, "the highest vector first");
    s[0].take(Injection::Nmi, Tracked::assume_new(), Tracked::assume_new());
    s[0].take(
        Injection::Interrupt { vector: 0xff },
        Tracked::assume_new(),
        Tracked::assume_new(),
    );
    let left = Events {
        nmi: false,
        interrupt: Some(0x41),
    };
    assert_eq!(s[0].events(), left);
    s[0].take(
        Injection::Interrupt { vector: 0x41 },
        Tracked::assume_new(),
        Tracked::assume_new(),
    );
    s[0].take(
        Injection::Interrupt { vector: 0x20 },
        Tracked::assume_new(),
        Tracked::assume_new(),
    );
    assert_eq!(s[0].events().interrupt, Some(0x00));
    s[0].park(running);
    s[0].discard(
        s[0].hold(0).ok().unwrap(),
        Tracked::assume_new(),
        Tracked::assume_new(),
    );
    s[0].park(create(&s[0], frame()));
    assert_eq!(s[0].events(), none, "a new VP has nothing asserted");
}

#[test]
fn vector_2_asserts_and_takes_the_nmi() {
    let s = slots::<u64, Frames>(1, Ghost::assume_new(), Ghost::assume_new());
    let none = Events {
        nmi: false,
        interrupt: None,
    };
    let nmi = Events {
        nmi: true,
        interrupt: None,
    };
    s[0].park(create(&s[0], frame()));
    s[0].assert(2, Tracked::assume_new());
    assert_eq!(s[0].events(), nmi, "hv-spec numbers the NMI as vector 2");
    s[0].take(
        Injection::Interrupt { vector: 2 },
        Tracked::assume_new(),
        Tracked::assume_new(),
    );
    assert_eq!(s[0].events(), none);
    s[0].give(Injection::Nmi, Tracked::assume_new(), Tracked::assume_new());
    assert_eq!(s[0].events(), nmi, "as a dispatch gives it");
    s[0].take(
        Injection::Interrupt { vector: 2 },
        Tracked::assume_new(),
        Tracked::assume_new(),
    );
    assert_eq!(s[0].events(), none, "taking vector 2 takes the NMI");
}

#[test]
fn a_deleted_vp_leaves_its_slot_empty() {
    let s = slots::<u64, Frames>(1, Ghost::assume_new(), Ghost::assume_new());
    let first = frame();
    let (freed, _) = s[0].discard(
        create(&s[0], first),
        Tracked::assume_new(),
        Tracked::assume_new(),
    );
    assert_eq!(freed, first);
    assert_eq!(s[0].hold(0).err(), Some(Observed::Empty));
    s[0].park(create(&s[0], frame()));
    let held = s[0].hold(0).ok().unwrap();
    s[0].discard(held, Tracked::assume_new(), Tracked::assume_new());
    assert_eq!(s[0].hold(0).err(), Some(Observed::Empty));
}

#[test]
fn a_delivery_names_the_cpu_that_runs_the_vp_once_its_hold_ended() {
    let s = slots::<u64, Frames>(1, Ghost::assume_new(), Ghost::assume_new());
    let (lock, history) = s[0].local();
    store(
        lock,
        history,
        Some(Local::power_up(0)),
        Tracked::assume_new(),
    );
    s[0].park(create(&s[0], frame()));
    let nmi = || {
        s[0].deliver(
            Ghost::assume_new(),
            Sender::Ipi(Ghost::assume_new()),
            Pend::Nmi,
        )
        .0
        .expect("an enabled receiver")
        .runner
    };
    assert_eq!(nmi(), None, "an idle VP takes it at its next dispatch");
    let running = s[0].run(s[0].hold(0).ok().unwrap(), 5);
    assert_eq!(nmi(), Some(5), "the CPU to kick");
    s[0].park(running);
    assert_eq!(nmi(), None);
    let handle = lock.acquire_read();
    assert!(handle.borrow().local.as_ref().is_some_and(|l| l.nmi));
    handle.release_read();
}

verus! {

fn target() -> Ghost<VpRef> {
    Ghost(VpRef { partition: 1, index: 0 })
}

fn addressed(
    slot: &Slot<u64, Frames>,
    vector: u8,
    _mark: &mut Tracked<LocalHistory::mark>,
) -> Option<addressed::AddressedReceipt> {
    let tracked none: Option<LocalHistory::sealed> = None;
    slot.assert_addressed(target(), vector, Tracked(_mark.borrow_mut()), Tracked(&none)).0
}

} // verus!
#[test]
fn addressed_fixed_marks_a_named_drop_but_not_an_absent_side() {
    let directory = super::super::tests::directory();
    let slot = directory.slot(1, 0);
    let (claim, mut mark, _) = create_marked(slot, frame());
    assert!(addressed(slot, 0x41, &mut mark).is_none());
    let (lock, history) = slot.local();
    let l = Local::power_up(0);
    let before = l.state(0);
    store(lock, history, Some(l), Tracked::assume_new());
    slot.park(claim);
    let running = slot.run(slot.hold(0).ok().unwrap(), 1);
    let dropped = addressed(slot, 0x41, &mut mark).unwrap();
    assert!(dropped.was_dirty);
    assert_eq!(dropped.runner, None, "a drop cannot require a kick");
    assert!(!addressed(slot, 0x41, &mut mark).unwrap().was_dirty);
    let h = lock.acquire_read();
    let l = h.borrow().local.as_ref().unwrap();
    assert_eq!(l.state(0), before);
    assert!(!l.dirty);
    h.release_read();
    slot.park(running);
}

#[test]
fn addressed_fixed_on_a_runner_takes_a_pending_vector_edge_triggered() {
    let directory = super::super::tests::directory();
    let slot = directory.slot(1, 0);
    let (claim, mut mark, _) = create_marked(slot, frame());
    let (lock, history) = slot.local();
    let mut l = Local::power_up(0);
    assert!(l.vlapic.set_apic_base(0xfee0_0d00, 39));
    assert!(l.vlapic.wrmsr(0x80f, 0x1ff).is_some());
    assert!(l.vlapic.wrmsr(0x808, 0x70).is_some());
    store(lock, history, Some(l), Tracked::assume_new());
    slot.park(claim);
    let running = slot.run(slot.hold(0).ok().unwrap(), 1);
    let sent = slot.deliver(
        target(),
        Sender::Vmm,
        Pend::Fixed {
            vector: 0x91,
            level: true,
        },
    );
    assert!(sent.0.is_some());
    let r = addressed(slot, 0x91, &mut mark).unwrap();
    assert_eq!(r.cached, (0, 7));
    assert_eq!(r.runner, Some(1));
    assert!(r.was_dirty);
    let h = lock.acquire_read();
    let l = h.borrow().local.as_ref().unwrap();
    assert_eq!(l.vlapic.rdmsr(0x824), Some(1 << 17), "IRR keeps the vector");
    assert_eq!(l.vlapic.rdmsr(0x81c), Some(0), "TMR now says edge");
    assert!(!l.dirty);
    h.release_read();
    slot.park(running);
}

#[test]
fn addressed_nmi_pends_off_bus_and_marks_even_a_repeated_receipt() {
    let directory = super::super::tests::directory();
    let slot = directory.slot(1, 0);
    let (claim, mut mark, _) = create_marked(slot, frame());
    assert!(addressed(slot, 2, &mut mark).is_none());
    let (lock, history) = slot.local();
    let mut l = Local::power_up(0);
    assert!(l.vlapic.set_apic_base(0xfee0_0000, 39));
    store(lock, history, Some(l), Tracked::assume_new());
    slot.park(claim);
    let shut = slot.park_shut(slot.hold(0).ok().unwrap(), Tracked::assume_new());

    let first = addressed(slot, 2, &mut mark).unwrap();
    assert!(first.was_dirty);
    assert_eq!(first.runner, None, "a shut slot has no runner");
    assert!(!addressed(slot, 2, &mut mark).unwrap().was_dirty);
    let h = lock.acquire_read();
    let l = h.borrow().local.as_ref().unwrap();
    assert!(l.nmi);
    assert!(!l.dirty);
    h.release_read();
    assert!(!slot.events().nmi, "stage A event words are untouched");
    assert_eq!(slot.hold(0).err(), Some(Observed::Shutdown));
    let running = slot.run(slot.hold_shut(shut), 1);
    assert_eq!(addressed(slot, 2, &mut mark).unwrap().runner, Some(1));
    slot.park(running);
}

#[test]
fn a_bus_fixed_receipt_distinguishes_no_match_from_a_disabled_match() {
    let s = slots::<u64, Frames>(1, Ghost::assume_new(), Ghost::assume_new());
    let slot = &s[0];
    let fixed = Pend::Fixed {
        vector: 0x41,
        level: true,
    };
    let deliver = |dest| slot.deliver_to(Ghost::assume_new(), dest, true, fixed).0;
    assert!(matches!(deliver(1), Receipt::NotNamed), "empty slot");

    let (lock, history) = slot.local();
    let mut l = Local::power_up(0);
    assert!(l.vlapic.set_apic_base(0xfee0_0d00, 39));
    l.activity = Activity::Halted;
    store(lock, history, Some(l), Tracked::assume_new());
    assert!(matches!(deliver(2), Receipt::NotNamed));
    let dropped = deliver(1);
    assert!(!dropped.wakes());
    assert!(matches!(dropped, Receipt::Dropped));
    {
        let (mut cell, hold) = lock.acquire_write();
        let l = cell.local.as_mut().unwrap();
        assert_eq!(l.vlapic.rdmsr(0x822), Some(0));
        assert_eq!(l.vlapic.rdmsr(0x81a), Some(0));
        assert!(l.vlapic.wrmsr(0x80f, 0x1ff).is_some());
        hold.release_write(cell);
    }
    assert!(matches!(deliver(2), Receipt::NotNamed));
    let hold = lock.acquire_read();
    assert_eq!(hold.borrow().local.as_ref().unwrap().vlapic.pending(), None);
    hold.release_read();
    let took = deliver(1);
    {
        let (mut cell, hold) = lock.acquire_write();
        let l = cell.local.as_mut().unwrap();
        assert_eq!(l.vlapic.rdmsr(0x822), Some(2));
        assert_eq!(l.vlapic.rdmsr(0x81a), Some(2));
        l.activity = Activity::Active;
        hold.release_write(cell);
    }
    assert!(took.wakes(), "halted at receipt, not at a later read");
    assert!(matches!(
        took,
        Receipt::Taken(Received { runner: None, .. })
    ));
}

#[test]
fn pin_pulses_match_the_full_id_and_can_reach_an_apic_off_the_bus() {
    use crate::apic::pin::pulse_at;
    use hv_vlapic::local::Pin::{Lint0, Lint1};

    let directory = super::super::tests::directory();
    let (lock, history) = directory.slot(1, 7).local();
    let pulse = |id, pin| pulse_at(lock, history, id, pin).0;
    assert!(matches!(pulse(0x107, Lint1), Receipt::NotNamed));
    let mut l = Local::power_up(0x107);
    l.activity = Activity::Halted;
    store(lock, history, Some(l), Tracked::assume_new());
    // Neither the xAPIC low byte, either bus broadcast, nor a truncated destination is the pin ID.
    for miss in [7, 0xff, u32::MAX.into(), 0x1_0000_0107] {
        assert!(matches!(pulse(miss, Lint1), Receipt::NotNamed));
    }
    assert!(matches!(pulse(0x107, Lint1), Receipt::Dropped), "masked");
    let (mut cell, h) = lock.acquire_write();
    let l = cell.local.as_mut().unwrap();
    assert!(!l.nmi);
    assert!(l.vlapic.set_apic_base(0xfee0_0000, 39));
    h.release_write(cell);
    assert!(matches!(pulse(0x107, Lint0), Receipt::Dropped), "PIC input");
    assert!(matches!(
        pulse(0x107, Lint1),
        Receipt::Taken(Activity::Halted)
    ));
    let (mut cell, h) = lock.acquire_write();
    let l = cell.local.as_mut().unwrap();
    assert!(l.nmi);
    l.activity = Activity::Active;
    h.release_write(cell);
    assert!(matches!(
        pulse(0x107, Lint1),
        Receipt::Taken(Activity::Active)
    ));
}

#[test]
fn a_bus_nmi_requires_a_match_but_not_software_enable() {
    let s = slots::<u64, Frames>(1, Ghost::assume_new(), Ghost::assume_new());
    let slot = &s[0];
    let (lock, history) = slot.local();
    let mut l = Local::power_up(0);
    l.activity = Activity::WaitForSipi;
    assert!(l.vlapic.set_apic_base(0xfee0_0100, 39));
    store(lock, history, Some(l), Tracked::assume_new());
    slot.park(create(slot, frame()));
    let nmi = || slot.deliver_to(Ghost::assume_new(), 0, false, Pend::Nmi).0;
    assert!(matches!(nmi(), Receipt::NotNamed), "off the bus");
    {
        let (mut cell, hold) = lock.acquire_write();
        let l = cell.local.as_mut().unwrap();
        assert!(!l.nmi);
        assert!(l.vlapic.set_apic_base(0xfee0_0900, 39));
        hold.release_write(cell);
    }
    let running = slot.run(slot.hold(0).ok().unwrap(), 5);
    let took = nmi();
    assert!(!took.wakes(), "an NMI doesn't start a VP waiting for SIPI");
    assert!(matches!(
        took,
        Receipt::Taken(Received {
            runner: Some(5),
            ..
        })
    ));
    slot.park(running);
    let hold = lock.acquire_read();
    assert!(hold.borrow().local.as_ref().unwrap().nmi);
    hold.release_read();
}

#[test]
fn holders_take_turns_on_a_vp() {
    const ROUNDS: u64 = 2000;
    let s = slots::<u64, Frames>(1, Ghost::assume_new(), Ghost::assume_new());
    s[0].park(create(&s[0], frame()));
    std::thread::scope(|scope| {
        for cpu in 0..2 {
            let slot = &s[0];
            scope.spawn(move || {
                let mut done = 0;
                while done < ROUNDS {
                    let Ok(held) = slot.hold(cpu) else {
                        continue;
                    };
                    let mut running = slot.run(held, cpu);
                    *running.get_mut() += 1;
                    slot.park(running);
                    done += 1;
                }
            });
        }
    });
    let mut held = s[0].hold(0).ok().unwrap();
    assert_eq!(*held.get_mut(), 2 * ROUNDS);
}
