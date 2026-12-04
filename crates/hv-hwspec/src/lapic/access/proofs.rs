// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the local APIC's register reads and writes.

use vstd::prelude::*;

use crate::lapic::regs::Reg;

use super::*;

verus! {

/// A TPR read returns bits 7:0 of the last TPR write, in either mode.
pub proof fn lemma_tpr_reads_back(pre: Apic, post: Apic, x2apic: bool, value: u64, e: Effect)
    requires
        write_allows(pre, post, Reg::Tpr, x2apic, value, e),
    ensures
        read_allows(post, Reg::Tpr, x2apic, value & 0xff),
{
    assert((((value & mask(31, 0)) as u32) & 0xff) as u8 as u64 == value & 0xff) by (bit_vector);
}

/// An ESR write latches the errors detected since the previous one, which an ESR read then
/// returns, and starts collecting errors afresh.
pub proof fn lemma_esr_latches(pre: Apic, post: Apic, x2apic: bool, value: u64, e: Effect)
    requires
        write_allows(pre, post, Reg::Esr, x2apic, value, e),
    ensures
        read_allows(post, Reg::Esr, x2apic, pre.ints.errors as u64),
        post.ints.errors == 0,
{
}

} // verus!
