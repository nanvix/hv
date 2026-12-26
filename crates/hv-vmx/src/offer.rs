// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the VMX backend offers hv's arch-neutral interface (`hv_virt::caps::Caps`): the exits
//! that a processor forces on or allows, how hv bounds a guest's run, the instructions that
//! guests execute natively, and the optional features. hv-virt states one set of capabilities for
//! every CPU, because a VP migrates between CPUs with the same intercepts: the ones that all CPUs
//! share (`meet`).
//!
//! The backend offers only what it implements: no VMX-preemption timer yet, so physical
//! interrupts bound a guest's run, and none of the optional features, whose controls stay off.

use hv_virt::caps::{self as virt, Intercepts, Native, TimeBound};
use vstd::prelude::*;

use crate::bits::bit;
use crate::caps::Caps;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

impl Caps {
    /// What the backend offers on this CPU (`spec::offer`).
    pub fn offer(&self) -> (c: virt::Caps)
        ensures
            c == spec::offer(self@, self.spec_keyid_bits(), self.spec_hypervisor()),
    {
        let v = &self.vmx;
        let forced = Intercepts {
            external_interrupt: bit(v.pinbased, 0),
            nmi: bit(v.pinbased, 3),
            hlt: bit(v.procbased, 7),
            mwait: bit(v.procbased, 10),
            monitor: bit(v.procbased, 29),
            pause: bit(v.procbased, 30),
            wbinvd: bit(v.procbased2, 6),
            rdpmc: bit(v.procbased, 11),
            cr8: bit(v.procbased, 19) || bit(v.procbased, 20),
            exceptions: 0,
        };
        let available = Intercepts {
            external_interrupt: bit(v.pinbased, 32),
            nmi: bit(v.pinbased, 35),
            hlt: bit(v.procbased, 39),
            mwait: bit(v.procbased, 42),
            monitor: bit(v.procbased, 61),
            pause: bit(v.procbased, 62),
            wbinvd: bit(v.procbased, 63) && bit(v.procbased2, 38),
            rdpmc: bit(v.procbased, 43),
            cr8: bit(v.procbased, 51) && bit(v.procbased, 52),
            exceptions: 0xffff_ffff,
        };
        virt::Caps {
            forced,
            available,
            time_bound: TimeBound::ExternalInterrupt,
            halt_state: bit(v.misc, 6) && !self.hypervisor,
            native: Native {
                rdtscp: bit(v.procbased2, 35),
                invpcid: bit(v.procbased2, 44),
                xsaves: bit(v.procbased2, 52),
                user_wait: bit(v.procbased2, 58),
            },
            apic_virtualization: false,
            posted_interrupts: false,
            shadowing: false,
            dirty_logging: false,
            phys_width: v.maxphyaddr.saturating_sub(self.keyid_bits),
            max_vp_tag: 0xffff,
        }
    }
}

/// The capabilities that CPUs offering `a` and `b` share (`spec::meet`): the exits that either
/// forces on, the exits that both allow, and the features that both have. hv folds the CPUs'
/// offers into one at boot, so that `Caps::allows` holds on every CPU where it holds for the
/// result (`proofs::lemma_meet_allows`).
pub fn meet(a: &virt::Caps, b: &virt::Caps) -> (c: virt::Caps)
    ensures
        c == spec::meet(*a, *b),
{
    let (x, y) = (&a.forced, &b.forced);
    let forced = Intercepts {
        external_interrupt: x.external_interrupt || y.external_interrupt,
        nmi: x.nmi || y.nmi,
        hlt: x.hlt || y.hlt,
        mwait: x.mwait || y.mwait,
        monitor: x.monitor || y.monitor,
        pause: x.pause || y.pause,
        wbinvd: x.wbinvd || y.wbinvd,
        rdpmc: x.rdpmc || y.rdpmc,
        cr8: x.cr8 || y.cr8,
        exceptions: x.exceptions | y.exceptions,
    };
    let (x, y) = (&a.available, &b.available);
    let available = Intercepts {
        external_interrupt: x.external_interrupt && y.external_interrupt,
        nmi: x.nmi && y.nmi,
        hlt: x.hlt && y.hlt,
        mwait: x.mwait && y.mwait,
        monitor: x.monitor && y.monitor,
        pause: x.pause && y.pause,
        wbinvd: x.wbinvd && y.wbinvd,
        rdpmc: x.rdpmc && y.rdpmc,
        cr8: x.cr8 && y.cr8,
        exceptions: x.exceptions & y.exceptions,
    };
    let timer = matches!(a.time_bound, TimeBound::GuestTimer)
        && matches!(
        b.time_bound,
        TimeBound::GuestTimer
    );
    let (x, y) = (&a.native, &b.native);
    virt::Caps {
        forced,
        available,
        time_bound: if timer {
            TimeBound::GuestTimer
        } else {
            TimeBound::ExternalInterrupt
        },
        halt_state: a.halt_state && b.halt_state,
        native: Native {
            rdtscp: x.rdtscp && y.rdtscp,
            invpcid: x.invpcid && y.invpcid,
            xsaves: x.xsaves && y.xsaves,
            user_wait: x.user_wait && y.user_wait,
        },
        apic_virtualization: a.apic_virtualization && b.apic_virtualization,
        posted_interrupts: a.posted_interrupts && b.posted_interrupts,
        shadowing: a.shadowing && b.shadowing,
        dirty_logging: a.dirty_logging && b.dirty_logging,
        phys_width: if a.phys_width <= b.phys_width {
            a.phys_width
        } else {
            b.phys_width
        },
        max_vp_tag: if a.max_vp_tag <= b.max_vp_tag {
            a.max_vp_tag
        } else {
            b.max_vp_tag
        },
    }
}

} // verus!
