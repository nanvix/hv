// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_virt::caps::{Intercepts, Native, TimeBound};

use super::*;
use crate::caps::{Controls, Raw, discover};
use crate::fixtures::NESTED;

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

#[test]
fn nested_vmx_offers_the_fallbacks() {
    let offer = discover(&NESTED).unwrap().offer();
    let idle = Intercepts {
        hlt: true,
        mwait: true,
        monitor: true,
        ..NONE
    };
    assert_eq!(offer.forced, idle);
    let all_but_wbinvd = Intercepts {
        external_interrupt: true,
        nmi: true,
        pause: true,
        rdpmc: true,
        cr8: true,
        exceptions: 0xffff_ffff,
        ..idle
    };
    assert_eq!(offer.available, all_but_wbinvd);
    assert_eq!(offer.time_bound, TimeBound::ExternalInterrupt);
    let all = Native {
        rdtscp: true,
        invpcid: true,
        xsaves: true,
        user_wait: true,
    };
    assert_eq!(offer.native, all);
    assert!(!offer.apic_virtualization && !offer.posted_interrupts);
    assert!(!offer.shadowing && !offer.dirty_logging);
}

#[test]
fn the_hlt_state_needs_no_hypervisor_below() {
    // WHPX's nested VMX reports the HLT activity state (IA32_VMX_MISC[6], set in `NESTED`) but
    // rejects entries in it, and CPUID.01H:ECX[31], also set, says that a hypervisor runs hv.
    assert!(!discover(&NESTED).unwrap().offer().halt_state);
    let bare = Raw {
        cpuid_1_ecx: NESTED.cpuid_1_ecx & !(1 << 31),
        ..NESTED
    };
    assert!(discover(&bare).unwrap().offer().halt_state);
}

#[test]
fn the_shared_offer_forces_what_any_cpu_forces() {
    let nested = discover(&NESTED).unwrap().offer();
    // A CPU that doesn't force the idle exits, allows WBINVD exiting, and lacks RDTSCP and the HLT
    // activity state.
    let other = Raw {
        true_controls: Controls {
            procbased: NESTED.true_controls.procbased & !0x2000_0480,
            ..NESTED.true_controls
        },
        procbased2: (NESTED.procbased2 | 0x40 << 32) & !(0x8 << 32),
        misc: NESTED.misc & !0x40,
        ..NESTED
    };
    let other = discover(&other).unwrap().offer();
    assert_eq!(other.forced, NONE);
    assert!(other.available.wbinvd && !other.native.rdtscp && !other.halt_state);
    let shared = meet(&nested, &other);
    assert_eq!(shared.forced, nested.forced);
    assert_eq!(shared.available, nested.available);
    assert!(!shared.native.rdtscp && shared.native.invpcid && !shared.halt_state);
    let with_wbinvd = Intercepts {
        wbinvd: true,
        ..shared.forced
    };
    assert!(other.allows(with_wbinvd) && !nested.allows(with_wbinvd));
    assert!(shared.allows(shared.forced) && !shared.allows(with_wbinvd));
}
