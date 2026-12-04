// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Activity, CHILD_CR0, Owned, Reg, Segment};
use crate::caps::{Caps, Intercepts, Native, TimeBound};

/// SVM-like capabilities: no halted state, nothing forced.
fn caps() -> Caps {
    let none = Intercepts {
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
    Caps {
        forced: none,
        available: none,
        time_bound: TimeBound::ExternalInterrupt,
        halt_state: false,
        native: Native {
            rdtscp: true,
            invpcid: true,
            xsaves: true,
            user_wait: false,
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
fn hv_parks_waiting_and_stopped_vps() {
    let caps = caps();
    assert!(Activity::Active.enterable(caps));
    assert!(!Activity::Halted.enterable(caps));
    assert!(Activity::Halted.enterable(Caps {
        halt_state: true,
        ..caps
    }));
    assert!(!Activity::WaitForSipi.enterable(caps));
    assert!(!Activity::Shutdown.enterable(caps));
}

#[test]
fn registers_exist_by_their_numbers() {
    assert!(Reg::Gpr(15).wf());
    assert!(!Reg::Gpr(16).wf());
    assert!(Reg::Dr(3).wf());
    assert!(!Reg::Dr(4).wf());
    assert!(Reg::Rip.wf());
}

#[test]
fn values_fit_the_register_width() {
    assert!(Reg::Selector(Segment::Cs).fits(0xffff));
    assert!(!Reg::Attributes(Segment::Tr).fits(0x1_0000));
    assert!(!Reg::IdtrLimit.fits(0x1_0000));
    assert!(Reg::Limit(Segment::Ds).fits(0xffff_ffff));
    assert!(!Reg::SysenterCs.fits(0x1_0000_0000));
    assert!(Reg::Base(Segment::Gs).fits(u64::MAX));
    assert!(Reg::PendingDebug.fits(0x1f) && !Reg::PendingDebug.fits(0x20));
}

#[test]
fn a_child_reads_its_own_cd_and_nw() {
    // CD (30) as the child wrote it, NW (29) clear; the CPU runs with both clear.
    let cr0 = Owned {
        mask: CHILD_CR0,
        shadow: 1 << 30,
    };
    assert_eq!(cr0.visible(0x8005_0033), 0xc005_0033);
    assert_eq!(cr0.visible(0x8005_0033 | (1 << 29)), 0xc005_0033);
}
