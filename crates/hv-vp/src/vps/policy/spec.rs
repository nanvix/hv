// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::div_mod::{lemma_basic_div, lemma_small_mod};
use vstd::arithmetic::power2::{lemma_pow2_pos, pow2};
use vstd::prelude::*;

use hv_abi_verus::policy::HANDLEABLE_MSRS;
use hv_spec::abi::field;
use hv_spec::abi::registers::*;
use hv_spec::abi::xsave::{area_size, features};
use hv_spec::hypercall::partition::handleable_msrs;
use hv_spec::hypercall::partition::proofs::lemma_handleable_msrs;

use super::{ALL, Limits, RESET_LIMITS};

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

/// Bit `k` of policy word `w` says whether `msrs` holds hv-abi's `HANDLEABLE_MSRS[k]`.
pub open spec fn bit_holds(w: u64, k: int, msrs: Set<nat>) -> bool {
    ((w >> k as u64) & 1 == 1) == msrs.contains(HANDLEABLE_MSRS@[k] as nat)
}

/// Policy word `w` holds the MSRs of `msrs` that hv can handle: bit `k` for hv-abi's
/// `HANDLEABLE_MSRS[k]`, and no bit from 16 up.
pub open spec fn policy_holds(w: u64, msrs: Set<nat>) -> bool {
    &&& w >> 16u64 == 0
    &&& forall|k: int| 0 <= k < 16 ==> #[trigger] bit_holds(w, k, msrs)
}

/// A new child's policy word holds every MSR that hv can handle.
pub proof fn lemma_all()
    ensures
        policy_holds(ALL, handleable_msrs()),
{
    assert(forall|k: u64| k < 16 ==> #[trigger] ((0xffffu64 >> k) & 1) == 1) by (bit_vector);
    assert(0xffffu64 >> 16u64 == 0) by (bit_vector);
    assert forall|k: int| 0 <= k < 16 implies #[trigger] bit_holds(ALL, k, handleable_msrs()) by {
        lemma_handleable_msrs(HANDLEABLE_MSRS@[k] as nat);
        assert((0xffffu64 >> (k as u64)) & 1 == 1);
    }
}

} // verus!
