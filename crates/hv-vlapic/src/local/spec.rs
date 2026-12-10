// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The vLAPIC's pins, signals and delivery choices within hv-hwspec's local-interrupt model.

use vstd::prelude::*;

use hv_hwspec::bits::bit;
use hv_hwspec::lapic::access::{Apic, LVT_MASK, lvt_index};
use hv_hwspec::lapic::local::{self, lint_allows, lint_delivery, pin_lvt};
use hv_hwspec::lapic::{receive_fixed, software_enabled};
use hv_hwspec::msr::ApicMode;

use super::{Pin, Signal};

verus! {

impl View for Pin {
    type V = local::Pin;

    open spec fn view(&self) -> local::Pin {
        match *self {
            Pin::Lint0 => local::Pin::Lint0,
            Pin::Lint1 => local::Pin::Lint1,
        }
    }
}

impl View for Signal {
    type V = local::Signal;

    open spec fn view(&self) -> local::Signal {
        match *self {
            Signal::Smi => local::Signal::Smi,
            Signal::Nmi => local::Signal::Nmi,
            Signal::Init => local::Signal::Init,
            Signal::ExtInt => local::Signal::ExtInt,
        }
    }
}

/// The model's signal that `s` stands for, if any.
pub open spec fn view_signal(s: Option<Signal>) -> Option<local::Signal> {
    match s {
        Some(signal) => Some(signal@),
        None => None,
    }
}

/// A pin's delivery before the error interrupt. Where the hardware model permits either result,
/// hv delivers fixed LINT1 interrupts as edges and drops legal fixed vectors while software-disabled.
pub open spec fn lint_delivers(
    pre: Apic,
    mode: ApicMode,
    pin: local::Pin,
    mid: Apic,
    signal: Option<local::Signal>,
) -> bool {
    let entry = pre.lvt[lvt_index(pin_lvt(pin))];
    let vector = (entry & 0xff) as u8;
    let fixed = (mode is XApic || mode is X2Apic) && entry & LVT_MASK == 0 && lint_delivery(
        entry,
    ) is Fixed;
    &&& lint_allows(pre, mode, pin, mid, signal)
    &&& fixed ==> {
        &&& receive_fixed(pre.ints, mid.ints, vector, pin is Lint0 && bit(entry as u64, 15))
        &&& vector >= 16 && !software_enabled(pre.ints) ==> mid == pre
    }
}

} // verus!
