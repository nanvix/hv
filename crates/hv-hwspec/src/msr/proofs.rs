// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the IA32_APIC_BASE writes.

use vstd::prelude::*;

use super::*;

verus! {

/// With the x2APIC locked, a processor in x2APIC mode stays in it: every IA32_APIC_BASE write
/// that doesn't raise #GP keeps x2APIC mode.
pub proof fn lemma_locked_stays_x2apic(x2apic: bool, maxphyaddr: u64, old: u64, new: u64)
    requires
        apic_mode(old) is X2Apic,
        !apic_base_write_faults(x2apic, true, maxphyaddr, old, new),
    ensures
        apic_mode(new) is X2Apic,
{
}

/// The default xAPIC base address FEE00000H, with BSP, EXTD, and EN set, is a value in x2APIC
/// mode that sets no reserved bit.
pub proof fn lemma_default_x2apic_base()
    ensures
        apic_mode(0xfee0_0d00) is X2Apic,
        !apic_base_reserved(39, 0xfee0_0d00),
{
    assert(bit(0xfee0_0d00, 11) && bit(0xfee0_0d00, 10)) by (compute);
    assert(0xfee0_0d00u64 & (mask(7, 0) | mask(9, 9) | mask(63, 39)) == 0) by (compute);
}

} // verus!
