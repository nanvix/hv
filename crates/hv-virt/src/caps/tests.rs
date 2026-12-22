// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{CHILD_EXCEPTIONS, Caps, Intercepts, Native, TimeBound};

const NONE: Intercepts = Intercepts {
    external_interrupt: false,
    nmi: false,
    hlt: false,
    mwait: false,
    monitor: false,
    pause: false,
    wbinvd: false,
    rdpmc: false,
    cr8: false,
    exceptions: 0,
};

/// What nested VMX under QEMU/WHPX offers (docs/nested-probe.md). It has no halted entry: WHPX
/// rejects VM entries in the HLT activity state, although it advertises that state.
fn nested_vmx() -> Caps {
    let mut forced = NONE;
    (forced.hlt, forced.mwait, forced.monitor) = (true, true, true);
    let mut available = forced;
    (available.external_interrupt, available.nmi, available.pause) = (true, true, true);
    (available.rdpmc, available.cr8) = (true, true);
    available.exceptions = u32::MAX;
    Caps {
        forced,
        available,
        time_bound: TimeBound::ExternalInterrupt,
        halt_state: false,
        native: Native {
            rdtscp: true,
            invpcid: true,
            xsaves: true,
            user_wait: true,
        },
        apic_virtualization: false,
        posted_interrupts: false,
        shadowing: false,
        dirty_logging: false,
        phys_width: 46,
        max_vp_tag: 0xffff,
    }
}

#[test]
fn allows_needs_every_forced_exit() {
    let caps = nested_vmx();
    let mut x = caps.forced;
    assert!(caps.allows(x));
    x.hlt = false;
    assert!(!caps.allows(x));
}

#[test]
fn allows_takes_only_available_exits() {
    let caps = nested_vmx();
    let mut x = caps.available;
    assert!(caps.allows(x));
    x.wbinvd = true;
    assert!(!caps.allows(x));
}

#[test]
fn a_child_always_intercepts_db_ac_rdpmc_cr8_hlt_monitor_and_mwait() {
    let caps = nested_vmx();
    // Bare metal doesn't force HLT, MONITOR, and MWAIT exiting on, as nested VMX does.
    let asked = Intercepts {
        hlt: false,
        mwait: false,
        monitor: false,
        exceptions: 1 << 14,
        ..caps.forced
    };
    assert!(!asked.child_safe());
    let x = asked.for_child();
    assert!(x.child_safe() && caps.allows(x));
    assert!(x.hlt, "a child's HLT always exits");
    assert!(
        x.mwait && x.monitor,
        "a child's MONITOR and MWAIT always exit"
    );
    assert_eq!(x.exceptions, (1 << 14) | CHILD_EXCEPTIONS);
    let mut without_ac = x;
    without_ac.exceptions &= !(1 << 17);
    assert!(!without_ac.child_safe());
    assert!(!Intercepts { rdpmc: false, ..x }.child_safe());
    assert!(!Intercepts { cr8: false, ..x }.child_safe());
    assert!(!Intercepts { hlt: false, ..x }.child_safe());
    assert!(!Intercepts { mwait: false, ..x }.child_safe());
    let mut no_monitor = x;
    no_monitor.monitor = false;
    assert!(!no_monitor.child_safe());
}
