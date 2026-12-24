// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-virt's capabilities from a processor's SVM capabilities.

use hv_hwspec::svm::caps::SvmCaps;
use hv_virt::caps::{Caps, Intercepts, Native, TimeBound};
use vstd::prelude::*;

use super::{EXCEPTIONS, MACHINE_CHECK};

verus! {

/// The exits that the backend forces on: machine checks alone.
pub open spec fn forced() -> Intercepts {
    Intercepts {
        external_interrupt: false,
        nmi: false,
        hlt: false,
        mwait: false,
        monitor: false,
        pause: false,
        wbinvd: false,
        rdpmc: false,
        cr8: false,
        exceptions: MACHINE_CHECK,
    }
}

/// The exits that the backend allows: every one of hv-virt's, each intercept that SVM has, but
/// #TS's (`EXCEPTIONS`). Exception vectors 2 and 9 are among them, though SVM has no intercept for
/// either (`intercepts::RESERVED_VECTORS`): asking for them changes nothing.
pub open spec fn available() -> Intercepts {
    Intercepts {
        external_interrupt: true,
        nmi: true,
        hlt: true,
        mwait: true,
        monitor: true,
        pause: true,
        wbinvd: true,
        rdpmc: true,
        cr8: true,
        exceptions: EXCEPTIONS,
    }
}

/// What the backend offers on a processor with SVM capabilities `svm`, whose guests run `native`
/// natively: `forced` and `available`, no guest timer, no halted state, none of the optional
/// features, the physical-address width, and VP tags 1 to FFFFh, as VMX's VPIDs. VP tags don't
/// depend on the processor's ASIDs: the backend gives each ASID on a CPU one VP tag and one nested
/// root (`asid::Pool`).
pub open spec fn offer(svm: SvmCaps, native: Native) -> Caps {
    Caps {
        forced: forced(),
        available: available(),
        time_bound: TimeBound::ExternalInterrupt,
        halt_state: false,
        native,
        apic_virtualization: false,
        posted_interrupts: false,
        shadowing: false,
        dirty_logging: false,
        phys_width: svm.phys_width,
        max_vp_tag: 0xffff,
    }
}

} // verus!
