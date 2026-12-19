// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::{Ghost, Tracked};
use vstd::rwlock::RwLock;

use super::unhalt;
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

/// What `f` reads of the APIC side in `lock`.
fn read<R>(lock: &RwLock<LocalCell, LocalPred>, f: impl FnOnce(&Local) -> R) -> R {
    let handle = lock.acquire_read();
    let r = f(handle.borrow().local.as_ref().expect("an APIC side"));
    handle.release_read();
    r
}

#[test]
fn a_halted_side_becomes_active_and_any_other_keeps_its_activity() {
    for (found, left) in [
        (Activity::Halted, Activity::Active),
        (Activity::Active, Activity::Active),
        (Activity::WaitForSipi, Activity::WaitForSipi),
    ] {
        let mut l = Local::power_up(0);
        l.activity = found;
        l.nmi = true;
        l.dirty = false;
        let lock = lock(Some(l));
        unhalt(&lock, Tracked::assume_new(), Tracked::assume_new());
        read(&lock, |l| {
            assert_eq!(l.activity, left);
            assert!(l.nmi, "the rest of the side stays");
            assert!(l.dirty, "the write marks the side dirty");
        });
    }
}

#[test]
fn a_slot_without_an_apic_side_keeps_none() {
    let lock = lock(None);
    unhalt(&lock, Tracked::assume_new(), Tracked::assume_new());
    let handle = lock.acquire_read();
    assert!(handle.borrow().local.is_none());
    handle.release_read();
}
