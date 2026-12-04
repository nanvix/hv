// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the local APIC timer's TSC-deadline mode.

use vstd::prelude::*;

use crate::lapic::access::{Apic, LVT_MASK, lvt_index};
use crate::lapic::regs::Lvt;

use super::*;

verus! {

/// In TSC-deadline mode, IA32_TSC_DEADLINE reads back what was last written.
pub proof fn lemma_deadline_reads_back(a: Apic, pre: u64, value: u64, post: u64)
    requires
        timer_mode(a) == 2,
        deadline_write_allows(a, pre, value, post),
    ensures
        deadline_read_allows(a, post, value),
{
}

/// An unmasked expiry disarms the timer, so it isn't due again until software arms it.
pub proof fn lemma_expiry_disarms(pre: Apic, deadline: u64, post: Apic, after: u64, tsc: u64)
    requires
        pre.lvt[lvt_index(Lvt::Timer)] & LVT_MASK == 0,
        expire_allows(pre, deadline, post, after),
    ensures
        !due(post, after, tsc),
{
}

} // verus!
