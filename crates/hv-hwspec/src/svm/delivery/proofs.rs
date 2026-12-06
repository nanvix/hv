// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about event delivery, as hv's SVM backend uses it: EXITINTINFO with V clear means that
//! the guest took the injected event; writing next RIP as RIP fixes an injected software
//! interrupt's return address; and a virtual interrupt that ignores the TPR is eligible exactly
//! where the guest can take an interrupt, which, with the VINTR intercept, is the interrupt window.

use vstd::prelude::*;

use super::*;
use crate::bits::*;
use crate::svm::event::*;

verus! {

/// At the first #VMEXIT after a VMRUN that injected an event, EXITINTINFO with V clear means that
/// the guest took it.
pub proof fn lemma_clear_info_means_taken(inj: u64, info: u64, taken: bool)
    requires
        first_exit_info_ok(inj, info, taken),
        event_valid(inj),
        !delivery_interrupted(info),
    ensures
        taken,
{
}

/// With next RIP written as RIP, an injected event's return address is RIP, whatever the
/// processor's next-RIP save.
pub proof fn lemma_return_fixed(inj: u64, rip: u64, nrips: bool, ret: u64)
    requires
        injected_return_ok(inj, rip, rip, nrips, ret),
    ensures
        ret == rip,
{
}

/// A virtual interrupt with V_IRQ and V_IGN_TPR set is eligible exactly when RFLAGS.IF and GIF are
/// set and no interrupt shadow holds, the points at which the guest can take a maskable interrupt.
/// With the VINTR intercept, the guest exits there instead: an interrupt window.
pub proof fn lemma_window(vi: u64, rflags: u64, state: u64, gif: bool)
    requires
        bit(vi, 8) && bit(vi, 20),
    ensures
        virtual_interrupt_eligible(vi, rflags, state, gif) == (gif && bit(rflags, 9)
            && !interrupt_shadow(state)),
{
}

} // verus!
