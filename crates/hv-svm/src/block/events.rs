// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The events at a block's entries and exits (V9; docs/architecture/svm-events-and-paging.md,
//! "Events without virtual NMIs"):
//! - the delivery that an exit interrupted, as its EXITINTINFO says (`interrupted`), which the run
//!   path reports as hv-virt's `ExitInfo::interrupted`;
//! - what an exit changes of the interrupt shadow, NMI blocking, and the windows
//!   (`Block::note_exit`);
//! - the virtual-interrupt word and the intercepts with which an entry opens the windows that the
//!   block's plan asks for (`Block::virtual_interrupt`, `Block::window_intercepts`), which the
//!   entry checks take (`entry::spec::entered`);
//! - the exits that report a window open (`window_exit`).
//!
//! For now the exits' side keeps what the layers below assume: no interrupted delivery, no change
//! at an exit, and no window.

#[cfg(verus_only)]
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::exit::Exit;
use vstd::prelude::*;

use super::Block;
use crate::intercepts::{IRET, VINTR};

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// The virtual-interrupt word's V_IRQ (bit 8): a virtual interrupt is pending (APM Vol. 2 Table
/// B-1, 060h; §15.21.4).
pub const V_IRQ: u64 = 0x100;

/// The virtual-interrupt word's V_IGN_TPR (bit 20): the pending virtual interrupt ignores V_TPR.
pub const V_IGN_TPR: u64 = 0x10_0000;

/// The virtual-interrupt word's V_INTR_MASKING (bit 24): the guest's RFLAGS.IF masks only virtual
/// interrupts, hv's masks physical ones, and the guest's CR8 is V_TPR (§15.21.1).
pub const V_INTR_MASKING: u64 = 0x100_0000;

/// The event whose delivery an exit interrupted, as its EXITINTINFO (088h) says
/// (`spec::interrupted`): none, for now.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub fn interrupted(exitintinfo: u64) -> (i: Option<Injection>)
    ensures
        i == spec::interrupted(exitintinfo),
{
    None
}

/// The window that an exit with code `code` reports open (`spec::window_exit`): none, for now.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub fn window_exit(code: u64) -> (e: Option<Exit>)
    ensures
        e == spec::window_exit(code),
{
    None
}

impl Block {
    /// Takes in what an exit with code `code` and EXITINTINFO `exitintinfo` left of the guest's
    /// events, and returns the delivery that the exit interrupted (`interrupted`). The run path
    /// calls it right after #VMEXIT, before it decodes the exit. For now it changes nothing.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn note_exit(&mut self, exitintinfo: u64, code: u64) -> (i: Option<Injection>)
        ensures
            i == spec::interrupted(exitintinfo),
            *final(self) == *old(self),
    {
        interrupted(exitintinfo)
    }

    /// The virtual-interrupt word (060h) with which the block enters (`spec::virtual_interrupt`).
    pub fn virtual_interrupt(&self) -> (v: u64)
        ensures
            v == spec::virtual_interrupt(self.guest()),
    {
        let masking = if self.controls.intercepts.external_interrupt {
            V_INTR_MASKING
        } else {
            0
        };
        let window = if self.controls.plan.interrupt_window {
            V_IRQ | V_IGN_TPR
        } else {
            0
        };
        masking | window
    }

    /// What the block's entry adds to the intercept vectors at 00Ch and 010h for the windows that
    /// its plan asks for (`spec::window_intercepts`).
    pub fn window_intercepts(&self) -> (w: (u32, u32))
        ensures
            w == spec::window_intercepts(self.guest()),
    {
        let c = &self.controls;
        let vintr = if c.plan.interrupt_window {
            VINTR
        } else {
            0
        };
        let nmi = c.nmi_blocked || matches!(c.plan.inject, Some(Injection::Nmi));
        let iret = if nmi {
            IRET
        } else {
            0
        };
        (vintr | iret, 0)
    }
}

} // verus!
