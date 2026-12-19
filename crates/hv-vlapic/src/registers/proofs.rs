// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the vLAPIC's register reads and writes: the model's bit ranges as the masks and
//! casts that the vLAPIC computes with.

use vstd::prelude::*;

use hv_hwspec::apic::{icr_vector, logical_id};
use hv_hwspec::bits::*;
use hv_hwspec::lapic::access::LVT_MASK;
use hv_hwspec::lapic::mode::{apic_wf, power_up};
use hv_hwspec::lapic::regs::{Lvt, lvt_status_bits, lvt_writable_bits};

use crate::fixed::proofs::lemma_fixed_wf;
use crate::fixed::spec::power_up_state;
use crate::regs::VERSION;

use super::Registers;

verus! {

/// `logical_id`, computed in 32 bits; its shift is in range.
pub proof fn lemma_logical_id(id: u32)
    ensures
        ((((id & 0xf_fff0) >> 4u32) << 16u32) | (1u32 << (id & 0xf))) as u64 == logical_id(id),
        id & 0xf < 16,
{
    assert(mask(19, 4) == 0xf_fff0 && mask(3, 0) == 0xf) by (compute);
    let x = id as u64;
    assert(((((id & 0xf_fff0) >> 4u32) << 16u32) | (1u32 << (id & 0xf))) as u64 == (((x & 0xf_fff0)
        >> 4u64) << 16u64) | (1u64 << ((x & 0xf) >> 0u64)) && id & 0xf < 16) by (bit_vector)
        requires
            x == id as u64,
    ;
}

/// The xAPIC ID read, ICR bits 31:0 with the delivery status clear, and ICR bits 63:32, in 32
/// bits.
pub proof fn lemma_reads(xapic_id: u8, icr: u64)
    ensures
        (((xapic_id as u32) << 24u32) as u64) == (xapic_id as u64) << 24u64,
        (((icr & 0xffff_efff) as u32) as u64) & !mask(12, 12) == icr & mask(31, 0) & !mask(12, 12),
        ((icr >> 32u64) as u32) as u64 == icr >> 32u64,
{
    assert(mask(12, 12) == 0x1000 && mask(31, 0) == 0xffff_ffff) by (compute);
    assert((((xapic_id as u32) << 24u32) as u64) == (xapic_id as u64) << 24u64) by (bit_vector);
    assert((((icr & 0xffff_efff) as u32) as u64) & !0x1000u64 == icr & 0xffff_ffff & !0x1000u64)
        by (bit_vector);
    assert(((icr >> 32u64) as u32) as u64 == icr >> 32u64) by (bit_vector);
}

/// A 32-bit value read as 64 bits has bits 63:32 clear.
pub proof fn lemma_u32_wide(x: u32)
    ensures
        (x as u64) >> 32u64 == 0,
{
    assert((x as u64) >> 32u64 == 0) by (bit_vector);
}

/// The ICR's vector, bits 7:0, as a mask and as a byte.
pub proof fn lemma_vector(icr: u64)
    ensures
        icr_vector(icr) == icr & 0xff,
        (icr & 0xff) as u8 == icr as u8,
{
    assert(mask(7, 0) == 0xff) by (compute);
    assert((icr & 0xff) >> 0u64 == icr & 0xff && (icr & 0xff) as u8 == icr as u8) by (bit_vector);
}

/// The registers' view is well formed: one flag per vector, and seven LVT entries.
pub broadcast proof fn lemma_registers_wf(r: Registers)
    ensures
        #[trigger] apic_wf(r@),
{
    lemma_fixed_wf(r.fixed);
}

/// The registers report the vLAPIC's version, their xAPIC ID is their x2APIC ID's bits 7:0, and
/// their CMCI entry, which the vLAPIC doesn't have, is masked.
pub proof fn lemma_registers_ids(r: Registers)
    ensures
        r@.version == VERSION,
        r@.xapic_id == r@.x2apic_id as u8,
        r@.lvt[0] == LVT_MASK,
{
}

/// The fixed-interrupt state that `Fixed::power_up` gives is the model's power-up one.
pub proof fn lemma_power_up(id: u32)
    ensures
        power_up_state() == power_up(id, VERSION).ints,
{
    assert(power_up_state().irr =~= power_up(id, VERSION).ints.irr);
    assert(power_up_state().isr =~= power_up(id, VERSION).ints.isr);
    assert(power_up_state().tmr =~= power_up(id, VERSION).ints.tmr);
}

/// Keeping ICR bits 31:0 and clearing bits 63:32 is a change to x2APIC mode that the model allows
/// for the ICR.
pub proof fn lemma_x2apic_icr(icr: u64)
    ensures
        (icr & mask(31, 0)) | ((icr & 0xffff_ffff) & mask(63, 32)) == icr & 0xffff_ffff,
{
    assert(mask(31, 0) == 0xffff_ffff && mask(63, 32) == 0xffff_ffff_0000_0000) by (compute);
    assert((icr & 0xffff_ffff) | ((icr & 0xffff_ffff) & 0xffff_ffff_0000_0000) == icr & 0xffff_ffff)
        by (bit_vector);
}

/// The fields that a write of `value` sets, computed from `value` as the model computes them
/// from its bits 31:0; `reserved` is the register's reserved bits.
pub proof fn lemma_writes(value: u64, reserved: u64)
    ensures
        ({
            let v = (value & mask(31, 0)) as u32;
            &&& (((v as u64) & !reserved) as u32) as u64 == value & 0xffff_ffff & !reserved
            &&& (v & 0xff) as u8 == value as u8
            &&& v & 0xff00_0000 == (value & 0xff00_0000) as u32
            &&& v & 0xf000_0000 == (value & 0xf000_0000) as u32
            &&& ((v & 0xff00_0000) as u64) << 32u64 == (value & 0xff00_0000) << 32u64
        }),
        mask(63, 32) == 0xffff_ffff_0000_0000,
        mask(31, 0) == 0xffff_ffff,
        mask(12, 12) == 0x1000,
        LVT_MASK | LVT_MASK == LVT_MASK,
{
    assert(mask(63, 32) == 0xffff_ffff_0000_0000 && mask(31, 0) == 0xffff_ffff) by (compute);
    assert(mask(12, 12) == 0x1000) by (compute);
    assert(0x1_0000u32 | 0x1_0000u32 == 0x1_0000u32) by (bit_vector);
    let v = (value & 0xffff_ffff) as u32;
    assert({
        &&& (((v as u64) & !reserved) as u32) as u64 == value & 0xffff_ffff & !reserved
        &&& (v & 0xff) as u8 == value as u8
        &&& v & 0xff00_0000 == (value & 0xff00_0000) as u32
        &&& v & 0xf000_0000 == (value & 0xf000_0000) as u32
        &&& ((v & 0xff00_0000) as u64) << 32u64 == (value & 0xff00_0000) << 32u64
    }) by (bit_vector)
        requires
            v == (value & 0xffff_ffff) as u32,
    ;
}

/// Bits that 32 bits hold read the same from a 64-bit write and from its bits 31:0.
pub proof fn lemma_low_bits(value: u64, b: u64)
    requires
        b <= 0xffff_ffff,
    ensures
        (((value & mask(31, 0)) as u32) as u64) & b == value & b,
{
    assert(mask(31, 0) == 0xffff_ffff) by (compute);
    assert((((value & 0xffff_ffff) as u32) as u64) & b == value & b) by (bit_vector)
        requires
            b <= 0xffff_ffff,
    ;
}

/// The LVT entries' writable and status bits.
pub proof fn lemma_lvt_bits()
    ensures
        lvt_writable_bits(Lvt::Timer) == 0x7_00ff,
        lvt_writable_bits(Lvt::Error) == 0x1_00ff,
        lvt_writable_bits(Lvt::Lint0) == 0x1_a7ff,
        lvt_writable_bits(Lvt::Lint1) == 0x1_a7ff,
        lvt_writable_bits(Lvt::Thermal) == 0x1_07ff,
        lvt_writable_bits(Lvt::Perf) == 0x1_07ff,
        lvt_status_bits(Lvt::Lint0) == 0x5000,
        lvt_status_bits(Lvt::Lint1) == 0x5000,
        lvt_status_bits(Lvt::Timer) == 0x1000,
        lvt_status_bits(Lvt::Thermal) == 0x1000,
        lvt_status_bits(Lvt::Perf) == 0x1000,
        lvt_status_bits(Lvt::Error) == 0x1000,
{
    assert(mask(7, 0) | mask(16, 16) | mask(18, 17) == 0x7_00ff) by (compute);
    assert(mask(7, 0) | mask(16, 16) == 0x1_00ff) by (compute);
    assert(mask(7, 0) | mask(10, 8) | mask(13, 13) | mask(16, 15) == 0x1_a7ff) by (compute);
    assert(mask(7, 0) | mask(10, 8) | mask(16, 16) == 0x1_07ff) by (compute);
    assert(mask(12, 12) | mask(14, 14) == 0x5000 && mask(12, 12) == 0x1000) by (compute);
}

/// The timer mode, bits 18:17 of an LVT timer entry, as a shift and a mask.
pub proof fn lemma_timer_mode(entry: u32)
    ensures
        bits(entry as u64, 18, 17) == (entry as u64 >> 17u64) & 3,
{
    assert(mask(18, 17) == 0x6_0000) by (compute);
    assert((entry as u64 & 0x6_0000) >> 17u64 == (entry as u64 >> 17u64) & 3) by (bit_vector);
}

/// The delivery mode, bits 10:8, and the trigger mode, bit 15, of a LINT0 or LINT1 entry, as the
/// shifts and masks that the vLAPIC computes with.
pub proof fn lemma_lint_entry(entry: u32)
    ensures
        bits(entry as u64, 10, 8) == ((entry >> 8u32) & 7) as u64,
        bit(entry as u64, 15) == (entry & 0x8000 != 0),
{
    assert(mask(10, 8) == 0x700 && 1u64 << 15u64 == 0x8000) by (compute);
    let x = entry as u64;
    assert((x & 0x700) >> 8u64 == ((entry >> 8u32) & 7) as u64 && (x & 0x8000 != 0) == (entry
        & 0x8000 != 0)) by (bit_vector)
        requires
            x == entry as u64,
    ;
}

} // verus!
