// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the vLAPIC's register reads and writes: the model's bit ranges as the masks and
//! casts that the vLAPIC computes with.

use vstd::prelude::*;

use hv_hwspec::apic::{icr_vector, logical_id};
use hv_hwspec::bits::*;
use hv_hwspec::lapic::access::LVT_MASK;
use hv_hwspec::lapic::regs::{Lvt, lvt_status_bits, lvt_writable_bits};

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

} // verus!
