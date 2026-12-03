// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the local APIC's register interface.

use vstd::prelude::*;

use crate::apic::icr_reserved_clear;
use crate::bits::*;

use super::*;

verus! {

/// WRMSR to the x2APIC ICR raises #GP exactly when `apic::icr_reserved_clear` says the value sets
/// a reserved bit: the register model and the IPI model agree.
pub proof fn lemma_icr_faults(version: u32, value: u64)
    ensures
        x2apic_reg(version, 0x830) == Some(Reg::Icr),
        wrmsr_faults(version, 0x830, value) == !icr_reserved_clear(value),
{
}

/// No LVT entry's writable bits overlap its read-only status bits.
pub proof fn lemma_lvt_bits_disjoint(e: Lvt)
    ensures
        lvt_writable_bits(e) & lvt_status_bits(e) == 0,
{
    assert((mask(7, 0) | mask(16, 16) | mask(18, 17)) & mask(12, 12) == 0) by (compute);
    assert((mask(7, 0) | mask(16, 16)) & mask(12, 12) == 0) by (compute);
    assert((mask(7, 0) | mask(10, 8) | mask(13, 13) | mask(16, 15)) & (mask(12, 12) | mask(14, 14))
        == 0) by (compute);
    assert((mask(7, 0) | mask(10, 8) | mask(16, 16)) & mask(12, 12) == 0) by (compute);
}

} // verus!
