// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The pins and signals of hv-hwspec's model of local interrupts that the vLAPIC's stand for.

use vstd::prelude::*;

use hv_hwspec::lapic::local;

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

} // verus!
