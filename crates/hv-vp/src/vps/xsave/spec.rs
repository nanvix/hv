// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_partition::ports::spec::cpuid_of;
use hv_partition::ports::vps::CpuidEntry;
use hv_spec::abi::cpu_support;
use hv_spec::abi::decode::{le_u32, le_u64};
use hv_spec::abi::xsave::{HEADER_END, area_size, features, has, mxcsr_init, xcomp_bv};
use hv_spec::state::CpuidKey;

use super::super::policy::Limits;
use super::super::policy::spec::{lemma_limits_ok, limits_ok};
use super::RESET_FEATURES;
use crate::record::{CPUID_ENTRIES, Record};

verus! {

/// `features` are the XSAVE components that a VP with CPUID table `cpuid` enables (hv-spec's
/// `xsave::features`): the port keeps them beside the table, which they size and lay out the
/// VP's XSAVE area for. Their compacted area fits the area's page.
pub closed spec fn features_ok(cpuid: Map<CpuidKey, (nat, nat, nat, nat)>, features: u64) -> bool {
    features == hv_spec::abi::xsave::features(cpuid) && area_size(features) <= 4096
}

/// What `features_ok` says.
pub proof fn lemma_features_ok(cpuid: Map<CpuidKey, (nat, nat, nat, nat)>, e: u64)
    ensures
        features_ok(cpuid, e) == (e == features(cpuid) && area_size(e) <= 4096),
{
}

/// A new VP's XSAVE components are those of its empty CPUID table.
pub proof fn lemma_reset_features()
    ensures
        features_ok(Map::empty(), RESET_FEATURES),
{
    assert((3u64 | 0u64) & 0x2e7u64 == 3u64) by (bit_vector);
    assert(area_size(RESET_FEATURES) == 576) by (compute_only);
}

/// A CPUID table's limits hold the XSAVE components that it enables.
pub proof fn lemma_limits_features(cpuid: Map<CpuidKey, (nat, nat, nat, nat)>, limits: Limits)
    requires
        limits_ok(cpuid, limits),
    ensures
        features_ok(cpuid, limits.features),
{
    lemma_limits_ok(cpuid, limits);
}

/// `area` is the XSAVE area of components `e` in its reset state (`xsave::reset_area`): MXCSR's
/// power-up value 1F80h, SSE's state in XSTATE_BV, XCOMP_BV for `e`, and zeros elsewhere.
pub open spec fn reset_bytes(e: u64, area: Seq<u8>) -> bool {
    &&& area.len() == 4096
    &&& area[24] == 0x80 && area[25] == 0x1f && area[512] == 2
    &&& le_u64(area, 520) == xcomp_bv(e)
    &&& forall|k: int|
        0 <= k < 4096 && k != 24 && k != 25 && k != 512 && !(520 <= k < 528) ==> #[trigger] area[k]
            == 0
}

/// MXCSR's byte `k` (hv-spec's `xsave::mxcsr_byte`) as XRSTORS loads it from XSAVE area `s`: the
/// area's, or its initial value's, 1F80h, where XSTATE_BV's SSE bit is clear (`xsave::rest`).
pub open spec fn mxcsr_loaded(s: Seq<u8>, k: int) -> u8 {
    if le_u64(s, 512) & 2 != 0 {
        s[k]
    } else {
        mxcsr_init(k)
    }
}

/// The CPUID key of `leaf`'s entry for `subleaf` if `exact`, or else for every subleaf: the keys
/// whose results a table gives for `leaf` and `subleaf` (`xsave::table_result`).
pub open spec fn key_of(leaf: nat, subleaf: nat, exact: bool) -> CpuidKey {
    CpuidKey {
        leaf,
        subleaf: if exact {
            Some(subleaf)
        } else {
            None
        },
    }
}

/// No two of CPUID entries `s` have the same key.
pub open spec fn keys_distinct(s: Seq<CpuidEntry>) -> bool {
    forall|a: int, b: int| #![trigger s[a], s[b]] 0 <= a < b < s.len() ==> s[a]@.0 != s[b]@.0
}

/// Record `rec`'s CPUID table is `cpuid`: the first `cpuid_len` entries of its table's frame,
/// which it holds at most `CPUID_ENTRIES` of, have distinct keys and give `cpuid`.
pub closed spec fn table_ok<B>(cpuid: Map<CpuidKey, (nat, nat, nat, nat)>, rec: Record<B>) -> bool {
    let entries = rec.cpuid_perm@.value()@.take(rec.cpuid_len as int);
    &&& rec.cpuid_len <= CPUID_ENTRIES
    &&& keys_distinct(entries)
    &&& cpuid_of(entries) == cpuid
}

/// What `table_ok` says.
pub proof fn lemma_table_ok<B>(cpuid: Map<CpuidKey, (nat, nat, nat, nat)>, rec: Record<B>)
    ensures
        table_ok(cpuid, rec) == {
            let entries = rec.cpuid_perm@.value()@.take(rec.cpuid_len as int);
            &&& rec.cpuid_len <= CPUID_ENTRIES
            &&& keys_distinct(entries)
            &&& cpuid_of(entries) == cpuid
        },
{
}

/// A record without CPUID entries has an empty CPUID table, as a new VP's does.
pub proof fn lemma_table_empty<B>(rec: Record<B>)
    requires
        rec.cpuid_len == 0,
    ensures
        table_ok(Map::empty(), rec),
{
    assert(rec.cpuid_perm@.value()@.take(0) =~= Seq::empty());
}

/// A record with another's CPUID entries has its CPUID table.
pub proof fn lemma_table_kept<B>(
    cpuid: Map<CpuidKey, (nat, nat, nat, nat)>,
    old: Record<B>,
    new: Record<B>,
)
    requires
        table_ok(cpuid, old),
        new.cpuid_len == old.cpuid_len,
        new.cpuid_perm@.value() == old.cpuid_perm@.value(),
    ensures
        table_ok(cpuid, new),
{
}

/// The PKRU that XSAVE area `area` of components `e` holds (`xsave::pkru`): PKRU's state, the
/// area's last component, if `e` has it, XSTATE_BV holds it (bit 9, in byte 513), and it lies past
/// the XSAVE header, as on every CPU; and 0, its initial configuration, otherwise. A CPU that
/// reports PKRU's component smaller than PKRU, which none does, reads as 0 too.
pub open spec fn pkru_of(e: u64, area: Seq<u8>) -> u32 {
    let size = cpu_support((0xd, 9)).0;
    let end = area_size(e);
    if has(e, 9) && area[513] & 2 != 0 && 4 <= size && HEADER_END + size <= end {
        le_u32(area, end - size)
    } else {
        0
    }
}

} // verus!
