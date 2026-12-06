// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the events at a block's entries and exits are (`events`).

use hv_virt::event::Injection;
use hv_virt::exit::Exit;
use hv_virt::guest::spec::Guest;
use vstd::prelude::*;

use super::{V_IGN_TPR, V_INTR_MASKING, V_IRQ};
use crate::intercepts::{IRET, VINTR};

verus! {

/// The event whose delivery an exit with EXITINTINFO `exitintinfo` interrupted: none, for now.
pub open spec fn interrupted(exitintinfo: u64) -> Option<Injection> {
    None
}

/// The window that an exit with code `code` reports open: none, for now.
pub open spec fn window_exit(code: u64) -> Option<Exit> {
    None
}

/// The virtual-interrupt word (060h) with which guest `g`'s block enters (§15.21):
/// - V_INTR_MASKING for a block with the INTR intercept, a child's, so that neither its RFLAGS.IF
///   nor its CR8 can hold off the physical interrupt that ends its run
///   (docs/architecture/svm-control-blocks.md, "Bounded runs"). The root's blocks run without it,
///   and take interrupts natively;
/// - for an interrupt window, a virtual interrupt that ignores V_TPR, which the VINTR intercept
///   (`window_intercepts`) turns into an exit as soon as the guest can take it, with RFLAGS.IF set
///   and no interrupt shadow (hv-hwspec's `delivery::virtual_interrupt_eligible`).
///
/// V_TPR is 0: a child's CR8 accesses exit, and the root's CR8 is the processor's.
pub open spec fn virtual_interrupt(g: Guest) -> u64 {
    let masking = if g.intercepts.external_interrupt {
        V_INTR_MASKING
    } else {
        0
    };
    let window = if g.interrupt_window {
        V_IRQ | V_IGN_TPR
    } else {
        0
    };
    masking | window
}

/// What guest `g`'s entry adds to the intercept vectors at 00Ch and 010h:
/// - VINTR, for an interrupt window;
/// - IRET, while hv tracks a blocked NMI, or injects an NMI, whose handler may return in the same
///   run. Its exit starts the step over the IRET that ends the blocking (svm-events-and-paging.md,
///   "Events without virtual NMIs").
///
/// Nothing at 010h.
pub open spec fn window_intercepts(g: Guest) -> (u32, u32) {
    let vintr = if g.interrupt_window {
        VINTR
    } else {
        0
    };
    let iret = if g.nmi_blocked || g.injection == Some(Injection::Nmi) {
        IRET
    } else {
        0
    };
    (vintr | iret, 0)
}

} // verus!
