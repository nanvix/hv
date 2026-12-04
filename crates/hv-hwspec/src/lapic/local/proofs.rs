// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the local interrupts of the LINT0, LINT1, and error entries.

use vstd::prelude::*;

use crate::lapic::access::{Apic, LVT_MASK, lvt_index};
use crate::lapic::regs::Lvt;
use crate::lapic::{lapic_wf, software_enabled};
use crate::msr::ApicMode;

use super::*;

verus! {

/// An interrupt at LINT0, whose entry delivers a legal vector as an unmasked, fixed interrupt,
/// makes the vector pending in the IRR of a globally and software-enabled APIC.
pub proof fn lemma_lint_fixed(
    pre: Apic,
    mode: ApicMode,
    post: Apic,
    signal: Option<Signal>,
    vector: u8,
)
    requires
        lapic_wf(pre.ints),
        mode is XApic || mode is X2Apic,
        software_enabled(pre.ints),
        pre.lvt[lvt_index(Lvt::Lint0)] & LVT_MASK == 0,
        lint_delivery(pre.lvt[lvt_index(Lvt::Lint0)]) is Fixed,
        vector == (pre.lvt[lvt_index(Lvt::Lint0)] & 0xff) as u8,
        vector >= 16,
        lint_allows(pre, mode, Pin::Lint0, post, signal),
    ensures
        signal is None,
        post.ints.irr[vector as int],
{
}

/// Once the APIC has recorded an error, no later error raises the error interrupt until an ESR
/// write clears the errors: they stay recorded, and with errors recorded, `error_allows` changes
/// nothing.
pub proof fn lemma_error_once(before: u32, mid: Apic, post: Apic, later: Apic, after: Apic)
    requires
        mid.ints.errors != 0,
        error_allows(before, mid, post),
        error_allows(post.ints.errors, later, after),
    ensures
        post.ints.errors != 0,
        after == later,
{
    let errors = mid.ints.errors;
    assert(errors | 0x40 != 0) by (bit_vector)
        requires
            errors != 0,
    ;
}

} // verus!
