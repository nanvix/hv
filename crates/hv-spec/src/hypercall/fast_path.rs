// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The enlightenments' fast paths (docs/abi.md, "Enlightenment fast paths"): the TLFS
//! hypercalls and MSRs that hv takes over from a child's VMM, all or none per fast path, for a
//! child whose VMM opts in during setup. The hypercall policy names the fast paths' calls, and the
//! MSR policy their MSRs. Both are fixed at finalization, and each fast path that they use must
//! have what it needs. hv-abi lists the fast paths, by bit: 0 the hypercall page, 1 the remote TLB
//! flush, 2 the IPI, 3 the VP index, 4 reference time, and 5 the MTRRs.
use vstd::prelude::*;

use hv_abi_verus::policy::{
    FAST_PATH_NEEDS, FAST_PATH_NEEDS_APIC, HYPERCALL_PAGE_MSRS, IPI_HYPERCALLS, MTRR_MSRS,
    REFERENCE_TIME_MSRS, REMOTE_FLUSH_HYPERCALLS, VP_INDEX_MSRS,
};

use crate::abi::field;
use crate::prim::*;
use crate::state::*;

pub mod proofs;

verus! {

/// The number of fast paths in hv-abi's list, which only grows at its end.
pub open spec fn count() -> nat {
    FAST_PATH_NEEDS@.len()
}

/// The TLFS hypercalls of fast path `f`, by call code.
pub open spec fn calls(f: nat) -> Set<nat> {
    if f == 1 {
        REMOTE_FLUSH_HYPERCALLS@.map_values(|c: u16| c as nat).to_set()
    } else if f == 2 {
        IPI_HYPERCALLS@.map_values(|c: u16| c as nat).to_set()
    } else {
        Set::empty()
    }
}

/// The synthetic MSRs of fast path `f`.
pub open spec fn msrs(f: nat) -> Set<nat> {
    if f == 0 {
        HYPERCALL_PAGE_MSRS@.map_values(|m: u32| m as nat).to_set()
    } else if f == 3 {
        VP_INDEX_MSRS@.map_values(|m: u32| m as nat).to_set()
    } else if f == 4 {
        REFERENCE_TIME_MSRS@.map_values(|m: u32| m as nat).to_set()
    } else {
        Set::empty()
    }
}

/// The MSRs of fast path `f`: its synthetic MSRs (`msrs`), or fast path 5's, IA32_MTRRCAP, the
/// MTRRs, and SYSCFG (`mtrr_msrs`). The policies' rules take a fast path's MSRs from here; the
/// queries that need only the synthetic ones, such as hv-vp's `vps` module's through `page_msrs`,
/// see `msrs` alone, so fast path 5 changes nothing in them. It's opaque, so that the queries that
/// only carry the rules, such as T6's, don't unfold it: the proofs that need its body reveal it.
#[verifier::opaque]
pub open spec fn fast_msrs(f: nat) -> Set<nat> {
    if f == 5 {
        mtrr_msrs()
    } else {
        msrs(f)
    }
}

/// Fast path 5's MSRs: hv-abi's `MTRR_MSRS`. It's opaque, so that the proofs that unfold `fast_msrs`
/// for every fast path, such as those of a call's validity, don't unfold its 30 MSRs:
/// `proofs::lemma_mtrr_msrs` states them where a proof needs them.
#[verifier::opaque]
pub open spec fn mtrr_msrs() -> Set<nat> {
    MTRR_MSRS@.map_values(|m: u32| m as nat).to_set()
}

/// Fast path `f` needs fast path `g`.
pub open spec fn needs(f: nat, g: nat) -> bool {
    f < count() && g < count() && field(FAST_PATH_NEEDS@[f as int] as nat, g, 2) == 1
}

/// Fast path `f` needs hv to keep the partition's APICs (stage B).
pub open spec fn needs_apic(f: nat) -> bool {
    f < count() && FAST_PATH_NEEDS_APIC@[f as int]
}

/// The hypercall page's MSRs, fast path 0's: the guest OS ID and the hypercall MSR.
pub open spec fn page_msrs() -> Set<nat> {
    msrs(0)
}

/// hv has fast path `f`: discovery's fast-path leaf sets bit `f`.
pub open spec fn has(platform: Platform, f: nat) -> bool {
    f < count() && field(platform.fast_paths, f, 2) == 1
}

/// hv keeps partition `part`'s APICs (stage B, vlapic-hv), as its VMM asked when it created it
/// (`Partition::apic`).
pub open spec fn has_apic(part: Partition) -> bool {
    part.apic
}

/// Partition `part` can have fast path `f`: hv keeps its APICs if `f` needs them.
pub open spec fn supported(part: Partition, f: nat) -> bool {
    needs_apic(f) ==> has_apic(part)
}

/// Partition `part` uses fast path `f`: its hypercall policy holds `f`'s calls, or its MSR policy
/// holds `f`'s MSRs.
pub open spec fn uses(part: Partition, f: nat) -> bool {
    ||| !calls(f).is_empty() && calls(f).subset_of(part.hypercall_policy)
    ||| !fast_msrs(f).is_empty() && fast_msrs(f).subset_of(part.policy.msrs)
}

/// Codes `codes` can be child `p`'s hypercall policy: each is a call of a fast path that hv has,
/// and they hold each fast path's calls whole or not at all, of fast paths that `p` can have.
pub open spec fn hypercall_policy_valid(s: State, p: PartitionId, codes: Set<nat>) -> bool {
    &&& forall|c: nat| #[trigger]
        codes.contains(c) ==> exists|f: nat| has(s.platform, f) && #[trigger] calls(f).contains(c)
    &&& forall|f: nat|
        f < count() ==> #[trigger] calls(f).disjoint(codes) || calls(f).subset_of(codes)
    &&& forall|f: nat|
        f < count() && !#[trigger] calls(f).disjoint(codes) ==> supported(s.partitions[p], f)
}

/// MSRs `set` can be child `p`'s MSR policy, as far as fast paths go: they hold each fast path's
/// MSRs whole or not at all, and only of fast paths that hv has and `p` can have.
pub open spec fn msr_policy_valid(s: State, p: PartitionId, set: Set<nat>) -> bool {
    &&& forall|f: nat|
        f < count() ==> #[trigger] fast_msrs(f).disjoint(set) || fast_msrs(f).subset_of(set)
    &&& forall|f: nat|
        f < count() && !#[trigger] fast_msrs(f).disjoint(set) ==> has(s.platform, f) && supported(
            s.partitions[p],
            f,
        )
}

/// Each fast path that partition `part` uses has the fast paths that it needs: each one with
/// hypercalls needs the hypercall page.
pub open spec fn needs_met(part: Partition) -> bool {
    forall|f: nat, g: nat| #[trigger] needs(f, g) && uses(part, f) ==> uses(part, g)
}

} // verus!
