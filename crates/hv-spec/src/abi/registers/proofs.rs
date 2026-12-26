// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::div_mod::lemma_div_basics;
use vstd::arithmetic::power2::lemma_pow2_pos;
use vstd::prelude::*;

use super::super::decode::vp::known_register;
use super::super::{register_value_valid, reset_value, segment, table};
use super::*;

verus! {

/// The empty CPUID table reports no feature.
pub proof fn lemma_empty_reports_none(leaf: nat, subleaf: nat, r: nat, bit: nat)
    ensures
        !reports(Map::empty(), leaf, subleaf, r, bit),
{
    lemma_pow2_pos(bit);
    lemma_div_basics(pow2(bit) as int);
}

/// A new VP's registers are valid: with the empty CPUID table that `CreateVp` gives a VP, each of
/// v0's registers (`decode::vp::known_register`), and its XSAVE state, may hold its reset value
/// (`abi::reset_value`).
pub proof fn lemma_reset_valid(id: RegId)
    requires
        known_register(id) || id == xsave::XSAVE_REST,
    ensures
        register_value_valid(Map::empty(), id, reset_value(id)),
{
    reveal(register_value_valid);
    let t = Map::<CpuidKey, (nat, nat, nat, nat)>::empty();
    lemma_pow2_pos((linear_width(t) - 1) as nat);
    lemma_pow2_pos(physical_width(t));
    if id == reg(name::RFLAGS) {
        assert(2u64 & 0xffff_ffff_ffc0_8028 == 0 && 2u64 & 2 != 0) by (bit_vector);
    } else if id == reg(name::CR0) {
        assert(0x6000_0010u64 & !0xe005_003fu64 == 0 && 0x6000_0010u64 & 0x8000_0000 == 0
            && 0x6000_0010u64 & 0x4000_0000 != 0) by (bit_vector);
    } else if id == reg(name::CR3) {
        let lam = gate(reports(t, 7, 1, EAX, 26), 0x6000_0000_0000_0000);
        assert(0u64 & !lam == 0) by (bit_vector);
    } else if id == reg(name::CR4) {
        let mask = !cr4_allowed(t);
        assert(0u64 & mask == 0) by (bit_vector);
    } else if id == reg(name::XFEM) {
        assert((3u64 | 0u64) & 0x2e7 == 3) by (bit_vector);
        assert(xsave::features(t) == 3);
        assert(1u64 & !3u64 == 0 && 1u64 & 1 != 0 && 1u64 & 4 == 0 && 1u64 & 0xe0 == 0)
            by (bit_vector);
    } else if id == reg(name::EFER) {
        let mask = !efer_allowed(t);
        assert(0u64 & mask == 0) by (bit_vector);
    } else if id == reg(name::STAR) {
        assert(0u64 & 0xffff_ffffu64 == 0) by (bit_vector);
    } else if id == reg(name::PAT) {
        reveal_with_fuel(memory_types, 9);
    } else if id == reg(name::MTRR_DEF_TYPE) || in_names(id, name::MTRR_PHYS_BASE0, 7) || in_names(
        id,
        name::MTRR_PHYS_MASK0,
        7,
    ) || in_names(id, name::MTRR_FIX64K_00000, 10) {
        lemma_empty_reports_none(1, 0, EDX, 12);
    } else if id == reg(name::CS) {
        assert(reset_value(id) == segment(0xFFFF_0000, 0xFFFF, 0xF000, 0x9B));
    } else if in_names(id, name::ES, 7) {
        assert(reset_value(id) % U64_RANGE as int == 0);
    } else if id == reg(name::IDTR) || id == reg(name::GDTR) {
        assert(reset_value(id) == table(0, 0xFFFF));
    }
}

/// The pending interruption's PIC origin, hv's own register, takes 0 and 1, and no other value,
/// whatever the VP's CPUID table.
pub proof fn lemma_origin_valid(t: Table, value: int)
    ensures
        register_value_valid(t, reg(name::PENDING_INTERRUPTION_ORIGIN), value) == (0 <= value < 2),
{
    reveal(register_value_valid);
}

/// The held events' registers take the values that `held::valid` allows, whatever the VP's CPUID
/// table.
pub proof fn lemma_held_valid(t: Table, id: RegId, value: int)
    requires
        held::names().contains(id),
    ensures
        register_value_valid(t, id, value) == held::valid(id, value),
{
    reveal(register_value_valid);
}

/// A pending interruption that holds nothing is no external interrupt (`pending_external`).
pub proof fn lemma_none_external()
    ensures
        !pending_external(0),
{
    reveal(pending_external);
}

} // verus!
