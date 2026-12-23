// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::{Ghost, Tracked};
use vstd::rwlock::RwLock;

use hv_virt::event::{Injection, Interruptibility, Plan};

use super::{Taken, plan_take};
use crate::apic::timer::Now;
use crate::apic::{Activity, Local, LocalCell, LocalPred};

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

/// Plans and takes for the APIC side in `lock`, with delivery to redo `redo`, blocking `state`,
/// no debug exception, the PIC's vector `pic`, and the VP's TSC `tsc`, which is the root's.
fn take(
    lock: &RwLock<LocalCell, LocalPred>,
    redo: Option<Injection>,
    state: Interruptibility,
    pic: Option<u8>,
    tsc: Option<u64>,
) -> Option<Taken> {
    plan_take(
        lock,
        Tracked::assume_new(),
        Tracked::assume_new(),
        Ghost::assume_new(),
        redo,
        state,
        false,
        pic,
        tsc.map(|tsc| Now {
            tsc,
            offset: 0,
            floor: 0,
        }),
    )
    .0
}

/// `take`'s plan, with whether it injects the PIC's vector fresh.
fn plan(
    lock: &RwLock<LocalCell, LocalPred>,
    redo: Option<Injection>,
    state: Interruptibility,
    pic: Option<u8>,
    tsc: Option<u64>,
) -> Option<(Plan, bool)> {
    take(lock, redo, state, pic, tsc).map(|t| (t.plan, t.pic))
}

/// What `f` reads of the APIC side in `lock`.
fn read<R>(lock: &RwLock<LocalCell, LocalPred>, f: impl FnOnce(&Local) -> R) -> R {
    let handle = lock.acquire_read();
    let r = f(handle.borrow().local.as_ref().expect("an APIC side"));
    handle.release_read();
    r
}

/// The plan's injection, with its windows: interrupt, then NMI.
fn injects(p: Plan) -> (Option<Injection>, bool, bool) {
    (p.inject, p.interrupt_window, p.nmi_window)
}

#[test]
fn a_slot_without_an_apic_side_plans_nothing() {
    let lock = lock(None);
    assert_eq!(plan(&lock, None, OPEN, Some(0x30), Some(0)), None);
    let handle = lock.acquire_read();
    assert!(handle.borrow().local.is_none());
    handle.release_read();
}

#[test]
fn a_vp_that_isnt_active_plans_nothing_until_hv_decides_that_it_wakes() {
    let mut l = x2apic();
    l.nmi = true;
    l.activity = Activity::Halted;
    let lock = lock(Some(l));
    assert_eq!(plan(&lock, None, OPEN, Some(0x30), Some(0)), None);
    read(&lock, |l| {
        assert!(l.nmi);
        assert_eq!(l.activity, Activity::Halted);
    });
}

#[test]
fn a_latched_init_or_sipi_plans_nothing_until_a_dispatch_applies_it() {
    for (init, sipi) in [(true, None), (false, Some(0x9a)), (true, Some(0x9a))] {
        let mut l = x2apic();
        l.nmi = true;
        (l.init, l.sipi) = (init, sipi);
        let lock = lock(Some(l));
        assert_eq!(plan(&lock, None, OPEN, Some(0x30), Some(0)), None);
        read(&lock, |l| {
            assert!(l.nmi);
            assert_eq!((l.init, l.sipi), (init, sipi));
        });
    }
}

#[test]
fn an_nmi_goes_first_and_leaves_the_vector_pending() {
    let mut l = x2apic();
    l.nmi = true;
    l.vlapic.assert_fixed(0x40, false);
    let lock = lock(Some(l));
    let (p, from) = plan(&lock, None, OPEN, None, None).unwrap();
    assert_eq!(injects(p), (Some(Injection::Nmi), true, false));
    assert!(!from);
    read(&lock, |l| {
        assert!(!l.nmi);
        assert_eq!(l.vlapic.pending(), Some(0x40));
    });
}

#[test]
fn the_highest_vector_moves_from_the_irr_to_the_isr() {
    let mut l = x2apic();
    l.vlapic.assert_fixed(0x30, false);
    l.vlapic.assert_fixed(0x51, false);
    let lock = lock(Some(l));
    let (p, from) = plan(&lock, None, OPEN, None, None).unwrap();
    assert_eq!(
        injects(p),
        (Some(Injection::Interrupt { vector: 0x51 }), false, false)
    );
    assert!(!from);
    read(&lock, |l| {
        // 51H is in service, in ISR word 2, and 30H, of a lower class, waits in IRR word 1.
        assert_eq!(l.vlapic.rdmsr(0x812), Some(1 << 17));
        assert_eq!(l.vlapic.rdmsr(0x822), Some(0));
        assert_eq!(l.vlapic.rdmsr(0x821), Some(1 << 16));
        assert_eq!(l.vlapic.pending(), None);
    });
}

#[test]
fn the_pics_vector_goes_first_only_while_lint0_takes_extint() {
    let mut l = x2apic();
    l.vlapic.assert_fixed(0x51, false);
    // LINT0 is masked at power-up, so the PIC's vector waits for it.
    let masked = lock(Some(l));
    let (p, from) = plan(&masked, None, OPEN, Some(0x20), None).unwrap();
    assert_eq!(p.inject, Some(Injection::Interrupt { vector: 0x51 }));
    assert!(!from);
    let mut l = x2apic();
    l.vlapic.assert_fixed(0x51, false);
    assert!(l.vlapic.wrmsr(0x835, 0x700).is_some());
    let extint = lock(Some(l));
    let (p, from) = plan(&extint, None, OPEN, Some(0x20), None).unwrap();
    assert_eq!(
        injects(p),
        (Some(Injection::Interrupt { vector: 0x20 }), true, false)
    );
    assert!(from);
    // The run page keeps the PIC's vector, so the vLAPIC's stays pending, with its window open.
    read(&extint, |l| assert_eq!(l.vlapic.pending(), Some(0x51)));
    // The PIC's and the vLAPIC's events of one vector are apart: the PIC's goes, the IRR's stays.
    let (p, from) = plan(&extint, None, OPEN, Some(0x51), None).unwrap();
    assert_eq!(
        injects(p),
        (Some(Injection::Interrupt { vector: 0x51 }), true, false)
    );
    assert!(from);
    read(&extint, |l| assert_eq!(l.vlapic.pending(), Some(0x51)));
}

#[test]
fn a_globally_disabled_vlapic_passes_the_pics_vector() {
    let mut l = Local::power_up(0);
    assert!(l.vlapic.set_apic_base(0xfee0_0100, 39));
    let lock = lock(Some(l));
    let (p, from) = plan(&lock, None, OPEN, Some(0x20), None).unwrap();
    // No vector of the vLAPIC's waits, so no window opens.
    assert_eq!(
        injects(p),
        (Some(Injection::Interrupt { vector: 0x20 }), false, false)
    );
    assert!(from);
}

#[test]
fn the_hold_says_whether_the_vlapic_accepts_the_pics_interrupts() {
    // LINT0 is masked at power-up; unmasked in ExtINT mode, it passes the PIC's interrupts.
    let masked = lock(Some(x2apic()));
    assert!(!take(&masked, None, OPEN, None, None).unwrap().accepts);
    let mut l = x2apic();
    assert!(l.vlapic.wrmsr(0x835, 0x700).is_some());
    let extint = lock(Some(l));
    assert!(take(&extint, None, OPEN, None, None).unwrap().accepts);
}

#[test]
fn a_plan_that_injects_nothing_fresh_takes_nothing() {
    let mut l = x2apic();
    l.nmi = true;
    l.vlapic.assert_fixed(0x51, false);
    let lock = lock(Some(l));
    // A delivery to redo goes first, as a redelivery, and the NMI and the vector wait.
    let redo = Some(Injection::Interrupt { vector: 0x22 });
    let (p, from) = plan(&lock, redo, OPEN, None, None).unwrap();
    assert_eq!(injects(p), (redo, true, true));
    assert!(!from);
    // So do an NMI and a vector that the VP can't take, for their windows.
    let shut = Interruptibility {
        interrupt_flag: false,
        shadow: false,
        nmi_blocked: true,
    };
    let (p, _) = plan(&lock, None, shut, None, None).unwrap();
    assert_eq!(injects(p), (None, true, true));
    read(&lock, |l| {
        assert!(l.nmi);
        assert_eq!(l.vlapic.pending(), Some(0x51));
    });
}

#[test]
fn a_due_timer_expires_before_the_plan() {
    let mut l = x2apic();
    // TSC-deadline mode, with vector 60H, armed at 1000.
    assert!(l.vlapic.wrmsr(0x832, 0x4_0060).is_some());
    l.vlapic.set_tsc_deadline(1000);
    let lock = lock(Some(l));
    let t = take(&lock, None, OPEN, None, Some(999)).unwrap();
    assert_eq!((t.plan.inject, t.deadline), (None, Some(1000)));
    let t = take(&lock, None, OPEN, None, Some(1000)).unwrap();
    assert_eq!(
        (t.plan.inject, t.deadline),
        (Some(Injection::Interrupt { vector: 0x60 }), None)
    );
}

#[test]
fn a_masked_due_timer_disarms_and_delivers_nothing() {
    let mut l = x2apic();
    // TSC-deadline mode, masked, with vector 60H, armed at 1000.
    assert!(l.vlapic.wrmsr(0x832, 0x5_0060).is_some());
    l.vlapic.set_tsc_deadline(1000);
    let lock = lock(Some(l));
    let (p, _) = plan(&lock, None, OPEN, None, Some(1000)).unwrap();
    assert_eq!(p.inject, None);
    read(&lock, |l| {
        assert_eq!(l.vlapic.armed_deadline(), None);
        assert_eq!(l.vlapic.pending(), None);
    });
}

#[test]
fn a_due_timer_with_an_illegal_vector_raises_the_error_interrupt() {
    let mut l = x2apic();
    // The error interrupt takes vector FEH, and the timer, in TSC-deadline mode, vector 5H.
    assert!(l.vlapic.wrmsr(0x837, 0xfe).is_some());
    assert!(l.vlapic.wrmsr(0x832, 0x4_0005).is_some());
    l.vlapic.set_tsc_deadline(1000);
    let lock = lock(Some(l));
    let (p, _) = plan(&lock, None, OPEN, None, Some(1000)).unwrap();
    assert_eq!(p.inject, Some(Injection::Interrupt { vector: 0xfe }));
    read(&lock, |l| assert_eq!(l.vlapic.armed_deadline(), None));
}
