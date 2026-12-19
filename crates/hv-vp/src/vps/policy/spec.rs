// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::div_mod::{lemma_basic_div, lemma_small_mod};
use vstd::arithmetic::power2::{lemma_pow2_pos, pow2};
use vstd::prelude::*;

use hv_abi_verus::policy::HANDLEABLE_MSRS;
use hv_abi_verus::register::register_name as name;
use hv_spec::abi::decode::vp::known_register;
use hv_spec::abi::field;
use hv_spec::abi::registers::*;
use hv_spec::abi::xsave::{area_size, features};

use super::{Limits, RESET_LIMITS};

verus! {

/// `limits` are what CPUID table `cpuid` lets a VP's registers hold (`registers::valid`): its
/// XSAVE components (hv-spec's `xsave::features`), whose compacted area fits the area's page, the
/// CR4 and EFER bits that it allows, its address widths, and whether it reports LAM, the MTRRs,
/// and RDTSCP or RDPID.
pub closed spec fn limits_ok(cpuid: Table, limits: Limits) -> bool {
    &&& limits.features == features(cpuid)
    &&& area_size(limits.features) <= 4096
    &&& limits.cr4 == cr4_allowed(cpuid)
    &&& limits.efer == efer_allowed(cpuid)
    &&& limits.linear as nat == linear_width(cpuid)
    &&& limits.physical as nat == physical_width(cpuid)
    &&& limits.lam == reports(cpuid, 7, 1, EAX, 26)
    &&& limits.mtrr == reports(cpuid, 1, 0, EDX, 12)
    &&& limits.tsc_aux == (reports(cpuid, 0x8000_0001, 0, EDX, 27) || reports(cpuid, 7, 0, ECX, 22))
}

/// What `limits_ok` says.
pub proof fn lemma_limits_ok(cpuid: Table, limits: Limits)
    ensures
        limits_ok(cpuid, limits) == {
            &&& limits.features == features(cpuid)
            &&& area_size(limits.features) <= 4096
            &&& limits.cr4 == cr4_allowed(cpuid)
            &&& limits.efer == efer_allowed(cpuid)
            &&& limits.linear as nat == linear_width(cpuid)
            &&& limits.physical as nat == physical_width(cpuid)
            &&& limits.lam == reports(cpuid, 7, 1, EAX, 26)
            &&& limits.mtrr == reports(cpuid, 1, 0, EDX, 12)
            &&& limits.tsc_aux == (reports(cpuid, 0x8000_0001, 0, EDX, 27) || reports(
                cpuid,
                7,
                0,
                ECX,
                22,
            ))
        },
{
}

/// Whether MTRR `n` of a VP whose CPUID table sets `limits` may hold the 64-bit value `v`, by its
/// limits alone: only 0 without the MTRRs; IA32_MTRR_DEF_TYPE, a type (bits 7:0) and its FE and E
/// flags (bits 11:10); a variable range's base, a type and bits 11:8 clear, and its mask, bits 10:0
/// clear, both below 2^MAXPHYADDR; and a fixed range's, eight types, none UC-.
pub open spec fn mtrr_allowed(limits: Limits, n: u32, v: u64) -> bool {
    if !limits.mtrr {
        v == 0
    } else if n == name::MTRR_DEF_TYPE.0 {
        v & !0xcffu64 == 0 && memory_types(v as int, 1, false)
    } else if n < name::MTRR_PHYS_MASK0.0 {
        v & 0xf00 == 0 && memory_types(v as int, 1, false) && (v as int) < pow2(
            limits.physical as nat,
        )
    } else if n < name::MTRR_FIX64K_00000.0 {
        v & 0x7ff == 0 && (v as int) < pow2(limits.physical as nat)
    } else {
        memory_types(v as int, 8, false)
    }
}

/// For a VP whose CPUID table `cpuid` sets `limits`, `mtrr_allowed` is hv-spec's
/// `registers::mtrr_valid`: the values that the set calls take.
pub proof fn lemma_mtrr_allowed(cpuid: Table, limits: Limits, n: u32, v: u64)
    requires
        limits_ok(cpuid, limits),
        known_register(n as nat),
        name::MTRR_DEF_TYPE.0 <= n < name::TSC_AUX.0,
    ensures
        mtrr_allowed(limits, n, v) == mtrr_valid(cpuid, n as nat, v as int),
{
}

/// An empty CPUID table's fields are zeros, so it reports no feature.
proof fn lemma_empty_field(leaf: nat, subleaf: nat, r: nat, shift: nat, range: nat)
    requires
        range > 0,
    ensures
        field(word(Map::empty(), leaf, subleaf, r), shift, range) == 0,
{
    assert(word(Map::empty(), leaf, subleaf, r) == 0);
    lemma_pow2_pos(shift);
    lemma_basic_div(0, pow2(shift) as int);
    lemma_small_mod(0, range);
}

/// A new VP's empty CPUID table sets `RESET_LIMITS`.
pub proof fn lemma_limits_reset()
    ensures
        limits_ok(Map::empty(), RESET_LIMITS),
{
    let t = Map::<hv_spec::state::CpuidKey, (nat, nat, nat, nat)>::empty();
    assert((3u64 | 0u64) & 0x2e7u64 == 3u64) by (bit_vector);
    assert(area_size(3) == 576) by (compute_only);
    lemma_empty_field(7, 0, ECX, 2, 2);
    lemma_empty_field(7, 0, ECX, 16, 2);
    lemma_empty_field(7, 0, EBX, 0, 2);
    lemma_empty_field(1, 0, ECX, 17, 2);
    lemma_empty_field(1, 0, ECX, 26, 2);
    lemma_empty_field(7, 0, EBX, 7, 2);
    lemma_empty_field(7, 0, EBX, 20, 2);
    lemma_empty_field(7, 0, ECX, 3, 2);
    lemma_empty_field(7, 1, EAX, 6, 2);
    lemma_empty_field(7, 1, EAX, 26, 2);
    lemma_empty_field(0x8000_0001, 0, EDX, 11, 2);
    lemma_empty_field(0x8000_0001, 0, EDX, 29, 2);
    lemma_empty_field(0x8000_0001, 0, EDX, 20, 2);
    lemma_empty_field(0x8000_0001, 0, EDX, 27, 2);
    lemma_empty_field(7, 0, ECX, 22, 2);
    lemma_empty_field(1, 0, EDX, 12, 2);
    lemma_empty_field(0x8000_0008, 0, EAX, 8, 0x100);
    lemma_empty_field(0x8000_0008, 0, EAX, 0, 0x100);
    assert(0x7ffu64 | 0u64 | 0u64 | 0u64 | 0u64 | 0u64 | 0u64 | 0u64 | 0u64 | 0u64 | 0u64
        == 0x7ffu64) by (bit_vector);
    assert(0u64 | 0u64 | 0u64 == 0u64) by (bit_vector);
    assert(cr4_allowed(t) == 0x7ff);
    assert(efer_allowed(t) == 0);
}

/// hv-abi's `HANDLEABLE_MSRS[k]`, the MSR of bit `k` of a policy word. It's opaque, as is
/// `handleable_len`, so that the `vps` module, which takes the words' contract as it is, sees
/// neither the list nor its length, and its queries don't change when the list grows.
#[verifier::opaque]
pub open spec fn handleable_at(k: int) -> nat {
    HANDLEABLE_MSRS@[k] as nat
}

/// The length of hv-abi's `HANDLEABLE_MSRS`: the bits that a policy word uses.
#[verifier::opaque]
pub open spec fn handleable_len() -> nat {
    HANDLEABLE_MSRS@.len()
}

/// Bit `k` of policy word `w` says whether `msrs` holds hv-abi's `HANDLEABLE_MSRS[k]`.
pub open spec fn bit_holds(w: u64, k: int, msrs: Set<nat>) -> bool {
    ((w >> k as u64) & 1 == 1) == msrs.contains(handleable_at(k))
}

/// Policy word `w` holds the MSRs of `msrs` that hv can handle: bit `k` for hv-abi's
/// `HANDLEABLE_MSRS[k]`, and no bit past the list's.
pub open spec fn policy_holds(w: u64, msrs: Set<nat>) -> bool {
    &&& w >> (handleable_len() as u64) == 0
    &&& forall|k: int| 0 <= k < handleable_len() ==> #[trigger] bit_holds(w, k, msrs)
}

} // verus!
