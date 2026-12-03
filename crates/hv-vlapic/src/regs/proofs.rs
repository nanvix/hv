// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the vLAPIC's register interface: the constants that it computes with are the
//! model's, for the version that the vLAPIC reports.

use vstd::prelude::*;

use hv_hwspec::bits::*;
use hv_hwspec::lapic::regs::{Lvt, Reg, has_lvt, reserved_bits};

use super::VERSION;

verus! {

/// The version has the thermal-sensor and performance-monitoring LVT entries but not the CMCI
/// entry, and no EOI-broadcast suppression.
pub proof fn lemma_version()
    ensures
        has_lvt(VERSION, Lvt::Thermal),
        has_lvt(VERSION, Lvt::Perf),
        !has_lvt(VERSION, Lvt::Cmci),
        !bit(VERSION as u64, 24),
{
    assert(bits(VERSION as u64, 23, 16) == 5 && !bit(VERSION as u64, 24)) by (compute);
}

/// The registers' reserved bits.
pub proof fn lemma_reserved_bits()
    ensures
        mask(23, 0) == 0x00ff_ffff,
        mask(31, 8) == 0xffff_ff00,
        mask(31, 13) | mask(11, 9) | mask(12, 12) == 0xffff_fe00,
        mask(31, 20) | mask(17, 16) | mask(13, 13) == 0xfff3_2000,
        mask(31, 4) | mask(2, 2) == 0xffff_fff4,
        reserved_bits(Reg::Lvt(Lvt::Timer), VERSION) == 0xfff8_ef00,
        reserved_bits(Reg::Lvt(Lvt::Error), VERSION) == 0xfffe_ef00,
        reserved_bits(Reg::Lvt(Lvt::Lint0), VERSION) == 0xfffe_0800,
        reserved_bits(Reg::Lvt(Lvt::Lint1), VERSION) == 0xfffe_0800,
        reserved_bits(Reg::Lvt(Lvt::Thermal), VERSION) == 0xfffe_e800,
        reserved_bits(Reg::Lvt(Lvt::Perf), VERSION) == 0xfffe_e800,
{
    assert(mask(23, 0) == 0x00ff_ffff && mask(31, 8) == 0xffff_ff00) by (compute);
    assert(mask(31, 13) | mask(11, 9) | mask(12, 12) == 0xffff_fe00) by (compute);
    assert(mask(31, 20) | mask(17, 16) | mask(13, 13) == 0xfff3_2000) by (compute);
    assert(mask(31, 4) | mask(2, 2) == 0xffff_fff4) by (compute);
    assert(reserved_bits(Reg::Lvt(Lvt::Timer), VERSION) == 0xfff8_ef00) by (compute);
    assert(reserved_bits(Reg::Lvt(Lvt::Error), VERSION) == 0xfffe_ef00) by (compute);
    assert(reserved_bits(Reg::Lvt(Lvt::Lint0), VERSION) == 0xfffe_0800) by (compute);
    assert(reserved_bits(Reg::Lvt(Lvt::Lint1), VERSION) == 0xfffe_0800) by (compute);
    assert(reserved_bits(Reg::Lvt(Lvt::Thermal), VERSION) == 0xfffe_e800) by (compute);
    assert(reserved_bits(Reg::Lvt(Lvt::Perf), VERSION) == 0xfffe_e800) by (compute);
}

} // verus!
