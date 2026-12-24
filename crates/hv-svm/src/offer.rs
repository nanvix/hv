// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the SVM backend offers hv's arch-neutral interface (`hv_virt::caps::Caps`). hv-virt states
//! one set of capabilities for every CPU, so the CPUs that run guests are those whose SVM
//! capabilities are the bootstrap processor's (`Caps::same`), and offer the same:
//! - every exit of hv-virt's can be on or off, but machine checks, which every control block
//!   intercepts (docs/architecture/svm-control-blocks.md, "Entry and exit"), and #TS, which none
//!   intercepts: its exit leaves the error code undefined and the saved RIP ambiguous (§15.12.11);
//! - physical interrupts bound a guest's run, since SVM has no preemption timer;
//! - there's no halted state, since VMRUN can't enter a halted guest;
//! - guests run RDTSCP, INVPCID, XSAVES, and XRSTORS natively where the processor has them, and
//!   there are no user-wait instructions;
//! - none of the optional features;
//! - the physical-address width, and VP tags 1 to FFFFh, as VMX's VPIDs, whatever ASIDs the
//!   processor has: each CPU's pool gives a VP tag that runs there an ASID of its own
//!   (`asid::Pool`), and only those ASIDs reach a VMCB.

use hv_virt::caps::{self as virt, Intercepts, Native, TimeBound};
use vstd::prelude::*;

use crate::caps::Caps;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Exception vector 18, #MC: every control block intercepts machine checks.
pub const MACHINE_CHECK: u32 = 0x4_0000;

/// The exceptions that a control block may intercept: every vector but 10, #TS. Vectors 2 and 9
/// have no intercept (`intercepts::RESERVED_VECTORS`), so asking for them changes nothing.
pub const EXCEPTIONS: u32 = 0xffff_fbff;

impl Caps {
    /// What the backend offers on this processor (`spec::offer`).
    pub fn offer(&self) -> (c: virt::Caps)
        ensures
            c == spec::offer(self@, self.spec_native()),
    {
        let svm = self.svm();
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
            exceptions: EXCEPTIONS,
        };
        virt::Caps {
            forced: Intercepts { exceptions: MACHINE_CHECK, ..none },
            available: all,
            time_bound: TimeBound::ExternalInterrupt,
            halt_state: false,
            native: self.native(),
            apic_virtualization: false,
            posted_interrupts: false,
            shadowing: false,
            dirty_logging: false,
            phys_width: svm.phys_width,
            max_vp_tag: 0xffff,
        }
    }

    /// Whether `other`'s capabilities are this processor's, so that the backend offers the same on
    /// both, VMRUN's checks pass on one exactly where they pass on the other, a VMCB's intercept
    /// vectors suit both, and so do the root's nested tables.
    pub fn same(&self, other: &Caps) -> (r: bool)
        ensures
            r == (self@ == other@ && self.spec_native() == other.spec_native()
                && self.spec_invlpgb() == other.spec_invlpgb() && self.spec_page_1g()
                == other.spec_page_1g()),
    {
        let (a, b) = (self.svm(), other.svm());
        let (x, y): (Native, Native) = (self.native(), other.native());
        a.revision == b.revision && a.nasid == b.nasid && a.features == b.features && a.long_mode
            == b.long_mode && a.phys_width == b.phys_width && a.linear_width == b.linear_width
            && a.guest_phys_width == b.guest_phys_width && a.cr4_supported == b.cr4_supported
            && a.efer_supported == b.efer_supported && x.rdtscp == y.rdtscp && x.invpcid
            == y.invpcid && x.xsaves == y.xsaves && x.user_wait == y.user_wait && self.invlpgb()
            == other.invlpgb() && self.page_1g() == other.page_1g()
    }
}

} // verus!
