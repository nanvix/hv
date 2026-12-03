// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Caps, Intercepts, Native, TimeBound};

const NONE: Intercepts = Intercepts {
    external_interrupt: false,
    nmi: false,
    hlt: false,
    mwait: false,
    monitor: false,
    pause: false,
    wbinvd: false,
};

/// What nested VMX under QEMU/WHPX offers (docs/nested-probe.md). It has no halted entry: WHPX
/// rejects VM entries in the HLT activity state, although it advertises that state.
fn nested_vmx() -> Caps {
    let mut forced = NONE;
    (forced.hlt, forced.mwait, forced.monitor) = (true, true, true);
    let mut available = forced;
    (available.external_interrupt, available.nmi, available.pause) = (true, true, true);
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
