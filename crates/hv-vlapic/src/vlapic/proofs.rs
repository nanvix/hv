// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for a VP's vLAPIC: IA32_APIC_BASE's mode and reserved bits as masks.

use vstd::prelude::*;

use hv_hwspec::bits::*;
use hv_hwspec::msr::{ApicMode, apic_base_reserved, apic_mode};

verus! {

/// The mode that IA32_APIC_BASE value `v` selects, from its EN (bit 11) and EXTD (bit 10) flags.
pub proof fn lemma_apic_mode(v: u64)
    ensures
        apic_mode(v) == if v & 0x800 != 0 {
            if v & 0x400 != 0 {
                ApicMode::X2Apic
            } else {
                ApicMode::XApic
            }
        } else if v & 0x400 != 0 {
            ApicMode::Invalid
        } else {
            ApicMode::Disabled
        },
{
    assert(1u64 << 11u64 == 0x800 && 1u64 << 10u64 == 0x400) by (compute);
}

/// IA32_APIC_BASE's reserved bits, bits 7:0, bit 9, and bits 63:MAXPHYADDR, as one mask.
pub proof fn lemma_reserved(v: u64, maxphyaddr: u64)
    requires
        maxphyaddr < 64,
    ensures
        apic_base_reserved(maxphyaddr, v) == (v & (0x2ff | u64::MAX << maxphyaddr) != 0),
{
    let high = (u64::MAX >> 0u64) & (u64::MAX << maxphyaddr);
    assert(mask(7, 0) | mask(9, 9) == 0x2ff) by (compute);
    assert(mask(63, maxphyaddr) == high);
    assert(high == u64::MAX << maxphyaddr) by (bit_vector)
        requires
            high == (u64::MAX >> 0u64) & (u64::MAX << maxphyaddr),
    ;
}

} // verus!
