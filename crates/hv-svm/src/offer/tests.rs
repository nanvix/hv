// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_virt::caps::CHILD_EXCEPTIONS;

use super::*;
use crate::caps::{Raw, discover};
use crate::fixtures::NPT;

/// No exit of hv-virt's.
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
fn the_offer_forces_machine_checks_and_leaves_out_ts() {
    let offer = discover(&NPT).unwrap().offer();
    // #MC, exception vector 18.
    let mc = Intercepts {
        exceptions: 1 << 18,
        ..NONE
    };
    assert_eq!(offer.forced, mc);
    // Every exception but #TS, vector 10.
    let all = Intercepts {
        external_interrupt: true,
        nmi: true,
        hlt: true,
        mwait: true,
        monitor: true,
        pause: true,
        wbinvd: true,
        rdpmc: true,
        cr8: true,
        exceptions: !(1 << 10),
    };
    assert_eq!(offer.available, all);
    // Every child's intercepts include #MC, and a block without it isn't allowed, nor one with #TS.
    assert_eq!(CHILD_EXCEPTIONS & mc.exceptions, mc.exceptions);
    let child = NONE.for_child();
    let ts = Intercepts {
        exceptions: child.exceptions | (1 << 10),
        ..child
    };
    assert!(offer.allows(child) && !offer.allows(NONE) && !offer.allows(ts));
}

#[test]
fn the_offer_has_no_timer_halted_state_or_optional_features() {
    let offer = discover(&NPT).unwrap().offer();
    assert_eq!(offer.time_bound, TimeBound::ExternalInterrupt);
    assert!(!offer.halt_state && !offer.apic_virtualization && !offer.posted_interrupts);
    assert!(!offer.shadowing && !offer.dirty_logging);
    let native = Native {
        rdtscp: true,
        invpcid: true,
        xsaves: true,
        user_wait: false,
    };
    assert_eq!(offer.native, native);
    // A 40-bit physical-address width, and VP tags up to FFFFh, whatever the processor's 16 ASIDs.
    assert_eq!((offer.phys_width, offer.max_vp_tag), (40, 0xffff));
}

#[test]
fn processors_with_other_capabilities_differ() {
    let npt = discover(&NPT).unwrap();
    assert!(npt.same(&discover(&NPT).unwrap()));
    let more_asids = Raw {
        cpuid_8000000a_ebx: 32,
        ..NPT
    };
    assert!(!npt.same(&discover(&more_asids).unwrap()));
    // RDTSCP alone, so that only the comparison of what guests run natively tells them apart.
    let no_rdtscp = Raw {
        cpuid_80000001_edx: NPT.cpuid_80000001_edx & !(1 << 27),
        ..NPT
    };
    assert!(!npt.same(&discover(&no_rdtscp).unwrap()));
    // INVLPGB, which changes every VMCB's intercept vectors.
    let invlpgb = Raw {
        cpuid_80000008_ebx: 1 << 3,
        ..NPT
    };
    assert!(!npt.same(&discover(&invlpgb).unwrap()));
}
