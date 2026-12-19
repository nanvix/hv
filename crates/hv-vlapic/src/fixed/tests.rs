// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::Fixed;

/// A software-enabled vLAPIC: the SVR's enable bit with spurious vector FFH.
fn enabled() -> Fixed {
    let mut f = Fixed::power_up();
    f.set_svr(0x1ff);
    f
}

#[test]
fn powers_up_software_disabled_and_drops_fixed_interrupts() {
    let mut f = Fixed::power_up();
    assert!(!f.software_enabled());
    assert_eq!(f.svr(), 0xff);
    f.receive(0x30, false);
    assert_eq!(f.pending(), None);
    assert_eq!(f.ppr(), 0);
}

#[test]
fn illegal_vectors_set_only_an_error() {
    let mut f = enabled();
    f.receive(0x0f, false);
    assert_eq!(f.pending(), None);
    assert_eq!(f.errors(), 0x40);
}

#[test]
fn dispatches_by_priority_and_ends_by_eoi() {
    let mut f = enabled();
    f.receive(0x30, false);
    assert_eq!(f.pending(), Some(0x30));
    f.dispatch(0x30);
    assert_eq!(f.ppr(), 0x30);
    // Class 2 isn't above the processor-priority class 3, nor is another class-3 vector.
    f.receive(0x20, false);
    f.receive(0x3f, false);
    assert_eq!(f.pending(), None);
    f.receive(0x41, true);
    assert_eq!(f.pending(), Some(0x41));
    f.dispatch(0x41);
    // A level-triggered interrupt's EOI is broadcast; an edge-triggered one's isn't.
    assert_eq!(f.eoi(), Some(0x41));
    assert_eq!(f.pending(), None);
    assert_eq!(f.eoi(), None);
    assert_eq!(f.pending(), Some(0x3f));
    f.dispatch(0x3f);
    assert_eq!(f.eoi(), None);
    assert_eq!(f.pending(), Some(0x20));
    f.dispatch(0x20);
    assert_eq!(f.eoi(), None);
    assert_eq!(f.pending(), None);
    // With nothing in service, an EOI changes nothing.
    assert_eq!(f.eoi(), None);
}

#[test]
fn suppressed_eoi_broadcasts() {
    let mut f = enabled();
    f.set_svr(0x11ff);
    f.receive(0x50, true);
    f.dispatch(0x50);
    assert_eq!(f.eoi(), None);
}

#[test]
fn undispatch_requests_a_dispatched_vector_again() {
    let mut f = enabled();
    f.receive(0x30, false);
    f.receive(0x51, true);
    f.dispatch(0x51);
    assert_eq!((f.pending(), f.ppr()), (None, 0x50));
    f.undispatch(0x51);
    assert_eq!((f.pending(), f.ppr()), (Some(0x51), 0));
    assert!(f.tmr().contains(0x51), "the trigger mode stays");
    // After an EOI ended its service, the vector is only requested again.
    f.dispatch(0x51);
    assert_eq!(f.eoi(), Some(0x51));
    f.undispatch(0x51);
    assert_eq!((f.pending(), f.ppr()), (Some(0x51), 0));
}

#[test]
fn the_task_priority_blocks_its_class_and_below() {
    let mut f = enabled();
    f.set_tpr(0x50);
    f.receive(0x5f, false);
    assert_eq!(f.pending(), None);
    f.receive(0x61, false);
    assert_eq!(f.pending(), Some(0x61));
}

#[test]
fn ppr_takes_the_tpr_unless_the_isrv_class_is_higher() {
    let mut f = enabled();
    f.receive(0x30, false);
    f.dispatch(0x30);
    f.set_tpr(0x37);
    assert_eq!(f.ppr(), 0x37);
    f.set_tpr(0x27);
    assert_eq!(f.ppr(), 0x30);
}

#[test]
fn cr8_is_the_task_priority_class() {
    let mut f = enabled();
    f.set_cr8(0xa);
    assert_eq!(f.tpr(), 0xa0);
    assert_eq!(f.cr8(), 0xa);
}
