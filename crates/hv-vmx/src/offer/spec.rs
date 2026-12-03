// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-virt's capabilities from the VMX capability MSRs (SDM Vol. 3D Appendix A): each exit by
//! its control's bit in its control-capability MSR, whose bits 31:0 are the controls that must be
//! 1 and bits 63:32 the controls that may be 1.

use hv_hwspec::bits::bit;
use hv_hwspec::vmx::caps::VmxCaps;
use hv_virt::caps::{Caps, Intercepts, Native, TimeBound};
use vstd::prelude::*;

verus! {

/// The exits that a processor with capabilities `c` forces on: external-interrupt exiting
/// (pin-based bit 0), NMI exiting (pin-based bit 3), HLT, MWAIT, MONITOR, and PAUSE exiting
/// (primary bits 7, 10, 29, and 30), RDPMC exiting (primary bit 11), CR8 exits where it forces
/// either CR8-load or CR8-store exiting on (primary bits 19 and 20), and WBINVD exiting (secondary
/// bit 6), which hv's VMCSs, with their secondary controls always on, can't turn off. No
/// exception exits are forced.
pub open spec fn forced(c: VmxCaps) -> Intercepts {
    Intercepts {
        external_interrupt: bit(c.pinbased, 0),
        nmi: bit(c.pinbased, 3),
        hlt: bit(c.procbased, 7),
        mwait: bit(c.procbased, 10),
        monitor: bit(c.procbased, 29),
        pause: bit(c.procbased, 30),
        wbinvd: bit(c.procbased2, 6),
        rdpmc: bit(c.procbased, 11),
        cr8: bit(c.procbased, 19) || bit(c.procbased, 20),
        exceptions: 0,
    }
}

/// The exits that a processor with capabilities `c` allows: the same controls' allowed
/// 1-settings, CR8 exits only where both CR8 controls may be 1, WBINVD exiting only where the
/// secondary controls can be activated (primary bit 31), and every exception, which the exception
/// bitmap selects.
pub open spec fn available(c: VmxCaps) -> Intercepts {
    Intercepts {
        external_interrupt: bit(c.pinbased, 32),
        nmi: bit(c.pinbased, 35),
        hlt: bit(c.procbased, 39),
        mwait: bit(c.procbased, 42),
        monitor: bit(c.procbased, 61),
        pause: bit(c.procbased, 62),
        wbinvd: bit(c.procbased, 63) && bit(c.procbased2, 38),
        rdpmc: bit(c.procbased, 43),
        cr8: bit(c.procbased, 51) && bit(c.procbased, 52),
        exceptions: 0xffff_ffff,
    }
}

/// What the backend offers on a processor with capabilities `c`, which runs under another
/// hypervisor if `hypervisor`:
/// - the exits that it forces on and allows;
/// - no guest timer;
/// - the HLT activity state where IA32_VMX_MISC[6] reports it, and no other hypervisor runs hv.
///   Nested VMX under WHPX rejects every entry in the HLT state (invalid guest state, exit reason
///   80000021h), MISC[6] notwithstanding, so hv doesn't trust the bit under a hypervisor;
/// - RDTSCP, INVPCID, XSAVES and XRSTORS, and the user-wait instructions where their secondary
///   controls (bits 3, 12, 20, and 26) can be 1, since hv's VMCSs then set them;
<<<<<<< HEAD
/// - none of the optional features.
pub open spec fn offer(c: VmxCaps, hypervisor: bool) -> Caps {
||||||| merged common ancestors
/// - none of the optional features.
pub open spec fn offer(c: VmxCaps) -> Caps {
=======
/// - none of the optional features;
/// - MAXPHYADDR less TME's key-ID bits as the physical-address width, and 16-bit VPIDs.
pub open spec fn offer(c: VmxCaps) -> Caps {
>>>>>>> origin/main
    Caps {
        forced: forced(c),
        available: available(c),
        time_bound: TimeBound::ExternalInterrupt,
        halt_state: bit(c.misc, 6) && !hypervisor,
        native: Native {
            rdtscp: bit(c.procbased2, 35),
            invpcid: bit(c.procbased2, 44),
            xsaves: bit(c.procbased2, 52),
            user_wait: bit(c.procbased2, 58),
        },
        apic_virtualization: false,
        posted_interrupts: false,
        shadowing: false,
        dirty_logging: false,
        phys_width: if c.tme_keyid_bits <= c.maxphyaddr {
            (c.maxphyaddr - c.tme_keyid_bits) as u64
        } else {
            0
        },
        max_vp_tag: 0xffff,
    }
}

/// The capabilities that CPUs offering `a` and `b` share, with the narrower physical-address
/// width and the fewer VP tags.
pub open spec fn meet(a: Caps, b: Caps) -> Caps {
    let (x, y) = (a.forced, b.forced);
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
    let (x, y) = (a.available, b.available);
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
    let (x, y) = (a.native, b.native);
    Caps {
        forced,
        available,
        time_bound: if a.time_bound is GuestTimer && b.time_bound is GuestTimer {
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
