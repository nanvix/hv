// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The vLAPIC's pins, signals and delivery choices within hv-hwspec's local-interrupt model.

use vstd::prelude::*;

use hv_hwspec::bits::bit;
use hv_hwspec::lapic::access::{Apic, LVT_MASK, lvt_index};
use hv_hwspec::lapic::local::{self, error_allows, lint_allows, lint_delivery, pin_lvt};
use hv_hwspec::lapic::{receive_fixed, software_enabled};
use hv_hwspec::msr::ApicMode;

use super::{Pin, PinReceipt, Signal};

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

impl PinReceipt {
    /// The signal-only projection: both a fixed receipt and a drop bypass the direct-signal path.
    pub open spec fn direct(self) -> Option<Signal> {
        match self {
            Self::Signal(s) => Some(s),
            _ => None,
        }
    }
}

/// The vector and trigger mode of an unmasked fixed pin on the APIC bus. LINT1 is always an edge.
pub open spec fn pin_fixed(pre: Apic, mode: ApicMode, pin: local::Pin) -> Option<(u8, bool)> {
    let entry = pre.lvt[lvt_index(pin_lvt(pin))];
    if (mode is XApic || mode is X2Apic) && entry & LVT_MASK == 0 && lint_delivery(entry) is Fixed {
        Some(((entry & 0xff) as u8, pin is Lint0 && bit(entry as u64, 15)))
    } else {
        None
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
    &&& lint_allows(pre, mode, pin, mid, signal)
    &&& pin_fixed(pre, mode, pin) matches Some((vector, level)) ==> {
        &&& receive_fixed(pre.ints, mid.ints, vector, level)
        &&& vector >= 16 && !software_enabled(pre.ints) ==> mid == pre
    }
}

/// The pin reports a fixed receipt exactly when its fixed entry takes its vector. Otherwise the
/// hardware rule distinguishes a direct signal from no delivery.
pub open spec fn pin_received(
    pre: Apic,
    mode: ApicMode,
    pin: local::Pin,
    mid: Apic,
    r: PinReceipt,
) -> bool {
    &&& lint_delivers(pre, mode, pin, mid, view_signal(r.direct()))
    &&& match pin_fixed(pre, mode, pin) {
        Some((v, _)) if v < 16 || software_enabled(pre.ints) => r == PinReceipt::Fixed(v),
        _ => !(r is Fixed),
    }
}

/// The complete vLAPIC step, including the first-error interrupt. Only a fixed receipt can
/// change the registers, and even an illegal vector cannot pend an error vector while disabled.
pub open spec fn pulse_allows(
    pre: Apic,
    mode: ApicMode,
    pin: local::Pin,
    post: Apic,
    r: PinReceipt,
) -> bool {
    &&& !(r is Fixed) ==> post == pre
    &&& !software_enabled(pre.ints) ==> post.ints.irr == pre.ints.irr && post.ints.tmr
        == pre.ints.tmr
    &&& exists|mid: Apic|
        #![trigger error_allows(pre.ints.errors, mid, post)]
        pin_received(pre, mode, pin, mid, r) && error_allows(pre.ints.errors, mid, post)
}

} // verus!
