// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::{Ghost, Tracked};
use vstd::rwlock::RwLock;

use super::{Pend, Sender, decode, pend};
use crate::apic::{Activity, Local, LocalCell, LocalPred};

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

/// VP 0's APIC side, in x2APIC mode and software-enabled.
fn x2apic() -> Local {
    let mut l = Local::power_up(0);
    assert!(l.vlapic.set_apic_base(0xfee0_0d00, 39));
    assert!(l.vlapic.wrmsr(0x80f, 0x1ff).is_some());
    l
}

/// Delivers `p` to the APIC side in `lock`.
fn send(lock: &RwLock<LocalCell, LocalPred>, p: Pend) -> Option<Activity> {
    pend(
        lock,
        Tracked::assume_new(),
        Ghost::assume_new(),
        Sender::Vmm,
        p,
    )
    .0
}

fn ipi(lock: &RwLock<LocalCell, LocalPred>, icr: u64, x2apic: bool) -> Option<Activity> {
    pend(
        lock,
        Tracked::assume_new(),
        Ghost::assume_new(),
        Sender::Ipi(Ghost::assume_new()),
        decode(icr, x2apic).expect("an ICR that delivers"),
    )
    .0
}

/// A fixed interrupt with `vector`, level-triggered if `level`.
fn fixed(vector: u8, level: bool) -> Pend {
    Pend::Fixed { vector, level }
}

/// What `f` reads of the APIC side in `lock`.
fn read<R>(lock: &RwLock<LocalCell, LocalPred>, f: impl FnOnce(&Local) -> R) -> R {
    let handle = lock.acquire_read();
    let r = f(handle.borrow().local.as_ref().expect("an APIC side"));
    handle.release_read();
    r
}

vstd::prelude::verus! {

fn vmm_fixed(l: &mut Local, vector: u8, level: bool) -> Option<Activity> {
    l.pend_fixed(
        vector,
        level,
        Ghost(hv_spec::prim::VpRef { partition: 1, index: 0 }),
        Ghost(Sender::Vmm),
    )
}

} // verus!
#[test]
fn an_owned_fixed_receiver_reports_acceptance_not_an_irr_change() {
    let mut l = x2apic();
    l.activity = Activity::Halted;
    assert_eq!(vmm_fixed(&mut l, 0x41, false), Some(Activity::Halted));
    let pending = l.state(0);
    assert_eq!(vmm_fixed(&mut l, 0x41, false), Some(Activity::Halted));
    assert_eq!(l.state(0), pending);
    assert!(l.vlapic.wrmsr(0x80f, 0xff).is_some());
    let disabled = l.state(0);
    assert_eq!(vmm_fixed(&mut l, 0x41, true), None);
    assert_eq!(
        l.state(0),
        disabled,
        "a named drop does not set the TMR bit"
    );
}

#[test]
fn fixed_interrupts_pend_in_the_irr_with_their_trigger_modes() {
    let lock = lock(Some(x2apic()));
    send(&lock, fixed(0x41, false));
    send(&lock, fixed(0x52, true));
    read(&lock, |l| {
        // Both are in IRR word 2, and only the level-triggered one in TMR word 2.
        assert_eq!(l.vlapic.rdmsr(0x822), Some((1 << 1) | (1 << 18)));
        assert_eq!(l.vlapic.rdmsr(0x81a), Some(1 << 18));
        assert_eq!(l.vlapic.pending(), Some(0x52));
        assert!(!l.nmi);
    });
}

#[test]
fn a_globally_disabled_vlapic_drops_a_fixed_interrupt_but_not_an_nmi() {
    let mut l = Local::power_up(0);
    assert!(l.vlapic.set_apic_base(0xfee0_0100, 39));
    let lock = lock(Some(l));
    send(&lock, fixed(0x41, false));
    send(&lock, Pend::Nmi);
    read(&lock, |l| {
        assert_eq!(l.vlapic.pending(), None);
        assert!(l.nmi);
    });
}

#[test]
fn an_ipi_rechecks_the_bus_and_reports_activity_under_the_receivers_lock() {
    let mut l = x2apic();
    l.activity = Activity::Halted;
    let lock = lock(Some(l));
    assert_eq!(ipi(&lock, 0x441, true), Some(Activity::Halted));
    {
        let (mut cell, handle) = lock.acquire_write();
        let l = cell.local.as_mut().unwrap();
        assert!(l.nmi);
        l.nmi = false;
        l.activity = Activity::WaitForSipi;
        assert!(l.vlapic.set_apic_base(0xfee0_0100, 39));
        handle.release_write(cell);
    }
    assert_eq!(ipi(&lock, 0x441, true), None);
    assert_eq!(ipi(&lock, 0x41, true), None);
    read(&lock, |l| assert!(!l.nmi));
    assert_eq!(send(&lock, Pend::Nmi), Some(Activity::WaitForSipi));
    read(&lock, |l| assert!(l.nmi));
}

#[test]
fn lowest_priority_is_edge_triggered_and_fixed_vector_two_is_not_an_nmi() {
    let mut l = x2apic();
    l.activity = Activity::WaitForSipi;
    let lock = lock(Some(l));
    send(&lock, fixed(0x41, true));
    assert_eq!(ipi(&lock, 0x8141, false), Some(Activity::WaitForSipi));
    read(&lock, |l| {
        assert_eq!(l.vlapic.rdmsr(0x822), Some(2));
        assert_eq!(l.vlapic.rdmsr(0x81a), Some(0));
    });
    {
        let (mut cell, handle) = lock.acquire_write();
        assert!(
            cell.local
                .as_mut()
                .unwrap()
                .vlapic
                .wrmsr(0x80f, 0xff)
                .is_some()
        );
        handle.release_write(cell);
    }
    assert_eq!(ipi(&lock, 0x41, true), None, "software-disabled");
    assert_eq!(ipi(&lock, 2, true), Some(Activity::WaitForSipi));
    read(&lock, |l| assert!(!l.nmi));
    assert_eq!(decode(0x141, true), None, "no x2APIC lowest priority");
    for mode in [2, 3, 7] {
        assert_eq!(decode(mode << 8, false), None);
    }
}

#[test]
fn an_icrs_init_and_sipi_latch_as_a_processor_would_take_them() {
    assert_eq!(decode(0xc500, false), Some(Pend::Init), "Linux's INIT");
    assert_eq!(decode(0x500, true), Some(Pend::Init));
    assert_eq!(decode(0x8500, true), None, "an INIT level de-assert");
    assert_eq!(decode(0x69a, false), Some(Pend::Sipi { vector: 0x9a }));
    let mut l = x2apic();
    l.activity = Activity::Halted;
    let lock = lock(Some(l));
    // A SIPI latches, and a second one doesn't replace it: the first would have started the VP.
    assert_eq!(ipi(&lock, 0x610, true), Some(Activity::Halted));
    assert_eq!(ipi(&lock, 0x620, true), Some(Activity::Halted));
    read(&lock, |l| assert_eq!((l.init, l.sipi), (false, Some(0x10))));
    // An INIT drops it, which it would overtake, and latches, and a SIPI latches after it.
    assert_eq!(ipi(&lock, 0xc500, true), Some(Activity::Halted));
    read(&lock, |l| assert_eq!((l.init, l.sipi), (true, None)));
    assert_eq!(ipi(&lock, 0x69a, true), Some(Activity::Halted));
    assert_eq!(ipi(&lock, 0xc500, true), Some(Activity::Halted));
    assert_eq!(ipi(&lock, 0x6a0, true), Some(Activity::Halted));
    read(&lock, |l| {
        assert_eq!((l.init, l.sipi), (true, Some(0xa0)));
        assert_eq!(
            l.activity,
            Activity::Halted,
            "the next dispatch applies them"
        );
        assert_eq!(
            l.vlapic.rdmsr(0x80f),
            Some(0x1ff),
            "the vLAPIC keeps its state"
        );
    });
}

#[test]
fn an_illegal_vector_raises_the_error_interrupt() {
    let mut l = x2apic();
    assert!(l.vlapic.wrmsr(0x837, 0xfe).is_some());
    let lock = lock(Some(l));
    send(&lock, fixed(5, false));
    read(&lock, |l| assert_eq!(l.vlapic.pending(), Some(0xfe)));
}

#[test]
fn a_software_disabled_vlapic_drops_a_fixed_interrupt_even_for_a_pending_vector() {
    let lock = lock(Some(x2apic()));
    send(&lock, fixed(0x41, false));
    {
        let (mut cell, handle) = lock.acquire_write();
        let l = cell.local.as_mut().expect("an APIC side");
        assert!(l.vlapic.wrmsr(0x80f, 0xff).is_some());
        handle.release_write(cell);
    }
    // The IRR keeps 41H, and the dropped level-triggered delivery sets no TMR bit.
    send(&lock, fixed(0x41, true));
    read(&lock, |l| {
        assert_eq!(l.vlapic.rdmsr(0x822), Some(1 << 1));
        assert_eq!(l.vlapic.rdmsr(0x81a), Some(0));
    });
}

#[test]
fn a_slot_without_an_apic_side_takes_nothing() {
    let lock = lock(None);
    assert_eq!(ipi(&lock, 0x400, true), None);
    let handle = lock.acquire_read();
    assert!(handle.borrow().local.is_none());
    handle.release_read();
}
