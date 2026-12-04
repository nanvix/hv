// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Injection, Interruptibility, plan};

const OPEN: Interruptibility = Interruptibility {
    interrupt_flag: true,
    shadow: false,
    nmi_blocked: false,
};

const NMI: Option<Injection> = Some(Injection::Nmi);
const INTERRUPT: Option<Injection> = Some(Injection::Interrupt { vector: 0x30 });

/// `plan`'s injection and windows (interrupt, NMI), with interrupt 0x30 pending if `interrupt`.
fn run(
    on: Option<Injection>,
    nmi: bool,
    interrupt: bool,
    s: Interruptibility,
) -> (Option<Injection>, bool, bool) {
    let p = plan(on, nmi, interrupt.then_some(0x30), s);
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
