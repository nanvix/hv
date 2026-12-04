// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The vLAPIC's local interrupt pins, LINT0 and LINT1, and what a local interrupt signals to the
//! VP directly, beside the fixed interrupts that the vLAPIC takes into its IRR. hv-hwspec's model
//! of local interrupts (`hv_hwspec::lapic::local`) says what each pin's LVT entry delivers.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// A local interrupt pin. Its view is hv-hwspec's `lapic::local::Pin`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pin {
    Lint0,
    Lint1,
}

/// What a local interrupt signals to the VP directly, bypassing the IRR and ISR. Its view is
/// hv-hwspec's `lapic::local::Signal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Signal {
    Smi,
    Nmi,
    Init,
    /// An external interrupt, whose vector the VMM's PIC supplies.
    ExtInt,
}

} // verus!
