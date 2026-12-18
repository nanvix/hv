// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::{Ghost, Tracked};
use vstd::rwlock::RwLock;

use hv_virt::event::{Injection, Interruptibility};

use super::untake;
use crate::apic::plan::plan_take;
use crate::apic::{Local, LocalCell, LocalPred};

/// What blocks nothing: RFLAGS.IF set, no interrupt shadow, and NMIs unblocked.
const OPEN: Interruptibility = Interruptibility {
    interrupt_flag: true,
    shadow: false,
    nmi_blocked: false,
};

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

/// Plans an entry for the APIC side in `lock`, and returns what it injects.
fn plan(lock: &RwLock<LocalCell, LocalPred>) -> Option<Injection> {
    plan_take(
        lock,
        Tracked::assume_new(),
        Tracked::assume_new(),
        Ghost::assume_new(),
        None,
        OPEN,
        false,
        None,
        None,
    )
    .0
    .unwrap()
    .plan
    .inject
}

/// Takes `i` back into the APIC side in `lock`.
fn take_back(lock: &RwLock<LocalCell, LocalPred>, i: Injection) {
    untake(
        lock,
        Tracked::assume_new(),
        Tracked::assume_new(),
        Ghost::assume_new(),
        i,
    );
}

/// What `f` reads of the APIC side in `lock`.
fn read<R>(lock: &RwLock<LocalCell, LocalPred>, f: impl FnOnce(&Local) -> R) -> R {
    let handle = lock.acquire_read();
    let r = f(handle.borrow().local.as_ref().expect("an APIC side"));
    handle.release_read();
    r
}

#[test]
fn a_vector_taken_back_leaves_the_isr_and_is_planned_again() {
    let mut l = x2apic();
    l.vlapic.assert_fixed(0x51, false);
    let lock = lock(Some(l));
    let vector = Injection::Interrupt { vector: 0x51 };
    assert_eq!(plan(&lock), Some(vector));
    read(&lock, |l| assert_eq!(l.vlapic.rdmsr(0x812), Some(1 << 17)));
    take_back(&lock, vector);
    read(&lock, |l| {
        assert_eq!(l.vlapic.rdmsr(0x812), Some(0));
        assert_eq!(l.vlapic.rdmsr(0x822), Some(1 << 17));
    });
    assert_eq!(plan(&lock), Some(vector));
}

#[test]
fn an_nmi_taken_back_pends_again() {
    let mut l = x2apic();
    l.nmi = true;
    let lock = lock(Some(l));
    assert_eq!(plan(&lock), Some(Injection::Nmi));
    read(&lock, |l| assert!(!l.nmi));
    take_back(&lock, Injection::Nmi);
    read(&lock, |l| assert!(l.nmi));
    assert_eq!(plan(&lock), Some(Injection::Nmi));
}

#[test]
fn vector_2_comes_back_as_the_nmi_and_a_lower_vector_has_no_irr_flag() {
    let lock = lock(Some(x2apic()));
    take_back(&lock, Injection::Interrupt { vector: 8 });
    read(&lock, |l| {
        assert!(!l.nmi);
        assert_eq!(l.vlapic.rdmsr(0x820), Some(0));
    });
    take_back(&lock, Injection::Interrupt { vector: 2 });
    read(&lock, |l| assert!(l.nmi));
}

#[test]
fn a_slot_without_an_apic_side_takes_nothing_back() {
    let lock = lock(None);
    take_back(&lock, Injection::Nmi);
    let handle = lock.acquire_read();
    assert!(handle.borrow().local.is_none());
    handle.release_read();
}
