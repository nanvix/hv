// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Injection, Interruptibility, debug_pending, plan};

const OPEN: Interruptibility = Interruptibility {
    interrupt_flag: true,
    shadow: false,
    nmi_blocked: false,
};

const NMI: Option<Injection> = Some(Injection::Nmi);
const INTERRUPT: Option<Injection> = Some(Injection::Interrupt { vector: 0x30 });

/// `plan`'s injection and windows (interrupt, NMI), with interrupt 0x30 pending if `interrupt`,
/// and no debug exception pending.
fn run(
    on: Option<Injection>,
    nmi: bool,
    interrupt: bool,
    s: Interruptibility,
) -> (Option<Injection>, bool, bool) {
    let p = plan(on, nmi, interrupt.then_some(0x30), s, false);
    (p.inject, p.interrupt_window, p.nmi_window)
}

#[test]
fn an_interrupted_delivery_goes_first_or_waits() {
    let fault = Some(Injection::Exception {
        vector: 14,
        error_code: Some(2),
    });
    assert_eq!(run(fault, true, true, OPEN), (fault, true, true));
    // The exit left NMIs unblocked: the NMI goes again, unless a shadow holds it back.
    assert_eq!(run(NMI, false, false, OPEN), (NMI, false, false));
    let shadow = Interruptibility {
        shadow: true,
        ..OPEN
    };
    assert_eq!(run(NMI, false, false, shadow), (None, false, true));
}

#[test]
fn a_held_delivery_asks_only_for_its_own_window() {
    let blocked = Interruptibility {
        nmi_blocked: true,
        ..OPEN
    };
    assert_eq!(run(NMI, false, true, blocked), (None, false, true));
    let cleared = Interruptibility {
        interrupt_flag: false,
        ..OPEN
    };
    assert_eq!(run(INTERRUPT, true, false, cleared), (None, true, false));
}

#[test]
fn an_nmi_goes_before_an_interrupt_unless_blocked() {
    assert_eq!(run(None, true, true, OPEN), (NMI, true, false));
    let blocked = Interruptibility {
        nmi_blocked: true,
        ..OPEN
    };
    assert_eq!(run(None, true, true, blocked), (INTERRUPT, false, true));
}

#[test]
fn interrupts_wait_for_the_flag_and_the_shadow() {
    let cleared = Interruptibility {
        interrupt_flag: false,
        ..OPEN
    };
    assert_eq!(run(None, false, true, cleared), (None, true, false));
    let shadow = Interruptibility {
        shadow: true,
        ..OPEN
    };
    assert_eq!(run(None, true, true, shadow), (None, true, true));
}

#[test]
fn a_pending_debug_exception_goes_before_fresh_events_but_not_before_a_delivery() {
    // The entry delivers the trap first, and both windows bring the guest back after it.
    let p = plan(None, true, Some(0x30), OPEN, true);
    assert_eq!(
        (p.inject, p.interrupt_window, p.nmi_window),
        (None, true, true)
    );
    // A delivery that an exit cut short goes in all the same, or waits only for its own window.
    let p = plan(INTERRUPT, true, None, OPEN, true);
    assert_eq!(
        (p.inject, p.interrupt_window, p.nmi_window),
        (INTERRUPT, false, true)
    );
    let cleared = Interruptibility {
        interrupt_flag: false,
        ..OPEN
    };
    let p = plan(INTERRUPT, true, None, cleared, true);
    assert_eq!(
        (p.inject, p.interrupt_window, p.nmi_window),
        (None, true, false)
    );
}

#[test]
fn a_single_step_or_a_breakpoint_that_dr7_enables_is_pending() {
    // DR7's reset value enables no breakpoint.
    assert!(debug_pending(0x10, 0x400), "a single step");
    assert!(!debug_pending(0x1, 0x400), "B0 without L0 or G0");
    assert!(debug_pending(0x1, 0x401), "B0 with L0");
    assert!(debug_pending(0x8, 0x480), "B3 with G3");
    assert!(
        !debug_pending(0x6, 0x403),
        "B1 and B2 with only breakpoint 0 enabled"
    );
    assert!(!debug_pending(0, 0x4ff), "nothing pending");
}
