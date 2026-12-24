// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::{Ghost, Tracked};
use vstd::rwlock::RwLock;

use hv_virt::event::{Injection, Interruptibility};

use super::{Halt, Waiting, hold};
use crate::apic::timer::Now;
use crate::apic::{Activity, Local, LocalCell, LocalPred};

/// What blocks nothing: RFLAGS.IF set, no interrupt shadow, and NMIs unblocked.
const OPEN: Interruptibility = Interruptibility {
    interrupt_flag: true,
    shadow: false,
    nmi_blocked: false,
};

/// RFLAGS.IF clear, as after `cli`.
const CLI: Interruptibility = Interruptibility {
    interrupt_flag: false,
    ..OPEN
};

/// RFLAGS.IF clear, in an NMI's handler.
const MASKED: Interruptibility = Interruptibility {
    nmi_blocked: true,
    ..CLI
};

/// RFLAGS.IF set, in an interrupt shadow, as right after `sti`.
const SHADOW: Interruptibility = Interruptibility {
    shadow: true,
    ..OPEN
};

/// An interrupt and a #GP, as deliveries to redo.
const VECTOR: Injection = Injection::Interrupt { vector: 0x22 };
const GP: Injection = Injection::Exception {
    vector: 13,
    error_code: Some(0),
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

/// VP 0's APIC side, in x2APIC mode, software-enabled, in activity `activity`, with LINT0 masked,
/// as at power-up, or unmasked in ExtINT mode (`extint`), so that it accepts the PIC's interrupts.
fn side(activity: Activity, extint: bool) -> Local {
    let mut l = Local::power_up(0);
    assert!(l.vlapic.set_apic_base(0xfee0_0d00, 39));
    assert!(l.vlapic.wrmsr(0x80f, 0x1ff).is_some());
    if extint {
        assert!(l.vlapic.wrmsr(0x835, 0x700).is_some());
    }
    l.activity = activity;
    l
}

/// `side`'s, halted, with vector 40H pending, or an NMI if `nmi`.
fn pending(nmi: bool) -> Local {
    let mut l = side(Activity::Halted, false);
    if nmi {
        l.nmi = true;
    } else {
        l.vlapic.assert_fixed(0x40, false);
    }
    l
}

/// The registers of a VP with blocking `state`, which ask for the VMM's window if `window`, and hold
/// nothing else to deliver.
fn regs(state: Interruptibility, window: bool) -> Waiting {
    with(state, window, None, false, false)
}

/// `regs`', with delivery to redo `redo`, the VMM's exception if `exception`, and a debug trap if
/// `debug`.
fn with(
    state: Interruptibility,
    window: bool,
    redo: Option<Injection>,
    exception: bool,
    debug: bool,
) -> Waiting {
    Waiting {
        redo,
        exception,
        state,
        debug,
        window,
    }
}

/// The hold's decision for the APIC side in `lock`, with the VMM's NMI if `nmi`, at TSC `tsc`.
fn at(
    lock: &RwLock<LocalCell, LocalPred>,
    nmi: bool,
    halting: bool,
    w: Waiting,
    pic: Option<u8>,
    tsc: u64,
) -> Option<Option<Halt>> {
    let (r, _) = hold(
        lock,
        Tracked::assume_new(),
        Tracked::assume_new(),
        Ghost::assume_new(),
        nmi,
        halting,
        w,
        pic,
        Now {
            tsc,
            offset: 0,
            floor: 0,
        },
    );
    r
}

/// `at`'s decision for a VP that doesn't halt, at TSC 0, without the VMM's NMI.
fn decide(lock: &RwLock<LocalCell, LocalPred>, w: Waiting, pic: Option<u8>) -> Option<Halt> {
    at(lock, false, false, w, pic, 0).expect("an APIC side")
}

/// The APIC side in `lock`.
fn read<R>(lock: &RwLock<LocalCell, LocalPred>, f: impl FnOnce(&Local) -> R) -> R {
    let handle = lock.acquire_read();
    let r = f(handle.borrow().local.as_ref().expect("an APIC side"));
    handle.release_read();
    r
}

#[test]
fn a_halted_vp_wakes_only_for_what_it_can_take_now() {
    let idle = |extint| side(Activity::Halted, extint);
    let (open, cli, masked) = (regs(OPEN, false), regs(CLI, false), regs(MASKED, false));
    // Deliveries in the registers: a vector that the VP can't take and one that it can, a #GP, the
    // VMM's exception, and a debug trap outside an interrupt shadow and in one.
    let held = with(CLI, false, Some(VECTOR), false, false);
    let ready = with(OPEN, false, Some(VECTOR), false, false);
    let fault = with(CLI, false, Some(GP), false, false);
    let raised = with(CLI, false, None, true, false);
    let trap = with(CLI, false, None, false, true);
    let shadowed = with(SHADOW, false, None, false, true);
    // The VMM's window, asked for while the VP can take an interrupt, can't, and holds a delivery.
    let (window, shut) = (regs(OPEN, true), regs(CLI, true));
    let blocked = with(SHADOW, true, Some(VECTOR), false, false);
    let cases = [
        // The vLAPIC's vector wakes the VP while RFLAGS.IF is set, and an NMI while NMIs aren't
        // blocked.
        (pending(false), open, None, Halt::Wake),
        (pending(false), cli, None, Halt::Sleep),
        (pending(true), cli, None, Halt::Wake),
        (pending(true), masked, None, Halt::Sleep),
        // A delivery to redo goes first: the VP's events wait while it can't take it.
        (pending(true), held, None, Halt::Sleep),
        (idle(false), ready, None, Halt::Wake),
        (idle(false), fault, None, Halt::Wake),
        // So do the VMM's exception, and a debug trap outside an interrupt shadow.
        (idle(false), raised, None, Halt::Wake),
        (idle(false), trap, None, Halt::Wake),
        (idle(false), shadowed, None, Halt::Sleep),
        // The PIC's vector wakes the VP while LINT0 takes ExtINT.
        (idle(false), open, Some(0x20), Halt::Sleep),
        (idle(true), open, Some(0x20), Halt::Wake),
        // The VMM's window opens once the VP could take the PIC's interrupt, with no delivery to
        // redo.
        (idle(true), window, None, Halt::Window),
        (idle(false), window, None, Halt::Sleep),
        (idle(true), shut, None, Halt::Sleep),
        (idle(true), blocked, None, Halt::Sleep),
    ];
    for (i, (local, w, pic, d)) in cases.into_iter().enumerate() {
        let got = decide(&lock(Some(local)), w, pic);
        assert_eq!(got, Some(d), "case {i}");
    }
}

#[test]
fn the_hold_writes_the_activity_that_the_decision_leaves() {
    let open = regs(OPEN, false);
    assert_eq!(at(&lock(None), false, true, open, None, 0), None);
    // An active VP that doesn't halt takes no decision; one that halts decides as a halted one.
    let mut l = side(Activity::Active, false);
    l.vlapic.assert_fixed(0x40, false);
    let active = lock(Some(l));
    assert_eq!(decide(&active, open, None), None);
    let woken = at(&active, false, true, open, None, 0);
    assert_eq!(woken, Some(Some(Halt::Wake)));
    read(&active, |l| assert_eq!(l.activity, Activity::Active));
    let idle = lock(Some(side(Activity::Active, false)));
    let slept = at(&idle, false, true, open, None, 0);
    assert_eq!(slept, Some(Some(Halt::Sleep)));
    read(&idle, |l| assert_eq!(l.activity, Activity::Halted));
    // A halted VP that wakes is active again, and one that waits for a SIPI takes nothing.
    let woken = lock(Some(pending(false)));
    assert_eq!(decide(&woken, open, None), Some(Halt::Wake));
    read(&woken, |l| assert_eq!(l.activity, Activity::Active));
    let sipi = lock(Some(side(Activity::WaitForSipi, true)));
    let slept = at(&sipi, true, false, regs(OPEN, true), Some(0x20), 0);
    assert_eq!(slept, Some(Some(Halt::Sleep)));
    read(&sipi, |l| assert_eq!(l.activity, Activity::WaitForSipi));
}

#[test]
fn the_timer_expires_and_the_vmms_nmi_pends_before_the_decision() {
    let mut l = side(Activity::Halted, false);
    // TSC-deadline mode, with vector 60H, armed at 1000.
    assert!(l.vlapic.wrmsr(0x832, 0x4_0060).is_some());
    l.vlapic.set_tsc_deadline(1000);
    let timer = lock(Some(l));
    let open = regs(OPEN, false);
    let early = at(&timer, false, false, open, None, 999);
    assert_eq!(early, Some(Some(Halt::Sleep)));
    let due = at(&timer, false, false, open, None, 1000);
    assert_eq!(due, Some(Some(Halt::Wake)));
    read(&timer, |l| assert_eq!(l.vlapic.armed_deadline(), None));
    // One-shot mode, whose count ends at 40 on a clock of half the TSC's frequency.
    let mut l = side(Activity::Halted, false);
    l.rate = 1 << 63;
    assert!(l.vlapic.wrmsr(0x832, 0x60).is_some());
    l.start_count();
    let count = lock(Some(l));
    let early = at(&count, false, false, open, None, 39);
    assert_eq!(early, Some(Some(Halt::Sleep)));
    let ended = at(&count, false, false, open, None, 40);
    assert_eq!(ended, Some(Some(Halt::Wake)));
    let nmi = lock(Some(side(Activity::Halted, false)));
    let woken = at(&nmi, true, false, regs(CLI, false), None, 0);
    assert_eq!(woken, Some(Some(Halt::Wake)));
    read(&nmi, |l| assert!(l.nmi));
}

#[test]
fn a_latched_init_or_sipi_goes_first_and_stays_for_the_next_dispatch() {
    for (init, sipi) in [(true, None), (false, Some(0x9a))] {
        // Ahead of an NMI that the VP can take, at its HLT and at a dispatch of a sleeping VP.
        for (activity, halting) in [
            (Activity::Active, true),
            (Activity::Halted, false),
            (Activity::WaitForSipi, false),
        ] {
            let mut l = pending(true);
            (l.activity, l.init, l.sipi) = (activity, init, sipi);
            let latched = lock(Some(l));
            let d = at(&latched, false, halting, regs(OPEN, true), None, 0);
            assert_eq!(d, Some(Some(Halt::Interrupt)));
            let asleep = if halting { Activity::Halted } else { activity };
            read(&latched, |l| {
                assert_eq!((l.activity, l.init, l.sipi), (asleep, init, sipi));
                assert!(l.nmi);
            });
        }
        // An active VP that doesn't halt takes no decision, whatever it latched.
        let mut l = side(Activity::Active, false);
        (l.init, l.sipi) = (init, sipi);
        assert_eq!(decide(&lock(Some(l)), regs(OPEN, false), None), None);
    }
}
