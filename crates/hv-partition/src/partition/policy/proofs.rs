// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::policy::{
    FAST_PATH_NEEDS_APIC, HANDLEABLE_MSRS, HYPERCALL_PAGE_MSRS, MSR_GUEST_OS_ID, MSR_HYPERCALL,
    REFERENCE_TIME_MSRS, VP_INDEX_MSRS,
};
use hv_spec::hypercall::fast_path::{
    calls, count, has, hypercall_policy_valid, msr_policy_valid, msrs, needs_apic,
};
use hv_spec::hypercall::partition::proofs::lemma_handleable_msrs;
use hv_spec::hypercall::partition::{
    handleable_msrs, in_setup, set_hypercall_policy, set_msr_policy,
};
use hv_spec::hypercall::{Call, valid};
use hv_spec::prim::*;
use hv_spec::state::{Partition, Policy, State};
use vstd::arithmetic::power2::{lemma_pow2_pos, lemma_pow2_strictly_increases, lemma2_to64, pow2};
use vstd::prelude::*;

use super::super::spec::*;
use super::*;
use crate::ports::spec::{msr_set, pool_of};

verus! {

/// The MSRs of the first `k + 1` ranges: those of the first `k`, and range `k`'s.
pub(super) proof fn lemma_msr_set_take(ranges: Seq<(u32, u32)>, k: int)
    requires
        0 <= k < ranges.len(),
    ensures
        msr_set(ranges.take(k + 1)) == msr_set(ranges.take(k)).union(
            Set::<nat>::range(ranges[k].0 as nat, ranges[k].1 as nat + 1),
        ),
{
    assert(ranges.take(k + 1).drop_last() =~= ranges.take(k));
    assert(ranges.take(k + 1).last() == ranges[k]);
}

/// Each MSR of range `k` is one of the ranges' MSRs.
pub(super) proof fn lemma_msr_set_holds(ranges: Seq<(u32, u32)>, k: int, m: nat)
    requires
        0 <= k < ranges.len(),
        ranges[k].0 <= m <= ranges[k].1,
    ensures
        msr_set(ranges).contains(m),
    decreases ranges.len(),
{
    let rest = ranges.drop_last();
    if k < ranges.len() - 1 {
        assert(rest[k] == ranges[k]);
        lemma_msr_set_holds(rest, k, m);
    } else {
        assert(ranges.last() == ranges[k]);
    }
}

/// A table whose VP directory gave child `p` the MSR policy `msrs`, and changed nothing else,
/// refines the state after SetMsrPolicy.
pub(super) proof fn lemma_msr_policy<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    msrs: Set<nat>,
)
    requires
        before.refines(pre),
        before.live(p),
        after == (Partitions { vps: after.vps, ..before }),
        after.vps.wf(),
        after.vps.cpus() == before.vps.cpus(),
        after.vps.enterable() == before.vps.enterable(),
        after.vps.msrs(p) == Some(msrs),
        forall|q: nat| q != p ==> #[trigger] after.vps.msrs(q) == before.vps.msrs(q),
        forall|q: nat| #[trigger] after.vps.hypercall_page(q) == before.vps.hypercall_page(q),
        forall|q: nat| #[trigger] after.vps.phase(q) == before.vps.phase(q),
        forall|q: nat| #[trigger] after.vps.vps(q) == before.vps.vps(q),
        forall|q: nat| #[trigger] after.vps.metadata(q) == before.vps.metadata(q),
        forall|q: nat| #[trigger] after.vps.tsc_offset(q) == before.vps.tsc_offset(q),
        after.vps.held() == before.vps.held(),
    ensures
        after.refines(set_msr_policy(pre, p, msrs)),
        crate::partition::o1::call::kept(after, before),
{
    crate::partition::o1::call::lemma_kept_root(before, after);
    let post = set_msr_policy(pre, p, msrs);
    assert(pre.partitions[p] == before.child_view(p));
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
    }
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        assert(before.vps.phase(q) == before.phase(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId, i: nat|
        #![trigger after.vps.vps(q)[i]]
        after.vps.vps(q).contains_key(i) implies after.vps.vps(q)[i].run is Idle by {
        assert(before.vps.vps(q)[i] == after.vps.vps(q)[i]);
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        if q == p {
            assert(post.partitions[q].policy == Policy { msrs });
        }
    }
    crate::partition::coverage::lemma_covers_kept(before, after);
    crate::partition::pool_side::lemma_hidden_kept(before, after);
    crate::partition::o1::table::lemma_discs_kept(before, after);
    crate::partition::o1::release::lemma_unreached_kept(before, after);
    crate::partition::o1::drops::lemma_drops_kept(before, after);
}

/// On a platform without fast paths with hypercalls, a hypercall policy with a code isn't valid:
/// no fast path of hv's takes the code.
pub(super) proof fn lemma_no_fast_paths(s: State, p: PartitionId, codes: Seq<u16>)
    requires
        s.platform.fast_paths == FAST_PATHS as nat,
        codes.len() > 0,
    ensures
        !hypercall_policy_valid(s, p, code_set(codes)),
{
    assert(code_set(codes).contains(codes.last() as nat));
    assert forall|f: nat| #[trigger] has(s.platform, f) implies calls(f).is_empty() by {
        if f > 0 {
            lemma_pow2_pos(0);
            lemma_pow2_strictly_increases(0, f);
            assert(FAST_PATHS as nat / pow2(f) == 0) by (nonlinear_arith)
                requires
                    FAST_PATHS < 2,
                    pow2(f) > pow2(0),
                    pow2(0) > 0,
            ;
        }
    }
}

/// hv has fast path 0, the hypercall page, on a platform that the table refines, exactly when bit 0
/// of `FAST_PATHS` is set.
pub(super) proof fn lemma_has_page(s: State)
    requires
        s.platform.fast_paths == FAST_PATHS as nat,
    ensures
        has(s.platform, 0) == (FAST_PATHS & 1 != 0),
{
    lemma2_to64();
    assert(count() == 5);
    let x = FAST_PATHS;
    assert((x & 1 != 0) == (x % 2 == 1)) by (bit_vector);
}

/// The VP index's and reference time's MSRs, fast paths 3 and 4's, aren't among those that hv can
/// handle yet, so a set of MSRs that it can handle holds none of them.
proof fn lemma_time_msrs_unhandled(set: Set<nat>)
    requires
        set.subset_of(handleable_msrs()),
    ensures
        msrs(3).disjoint(set),
        msrs(4).disjoint(set),
{
    VP_INDEX_MSRS@.map_values(|m: u32| m as nat).to_set_ensures();
    REFERENCE_TIME_MSRS@.map_values(|m: u32| m as nat).to_set_ensures();
    assert forall|m: nat|
        msrs(3).contains(m) || msrs(4).contains(m) implies !#[trigger] set.contains(m) by {
        lemma_handleable_msrs(m);
        if set.contains(m) {
            let i = choose|i: int|
                0 <= i < HANDLEABLE_MSRS@.len() && #[trigger] HANDLEABLE_MSRS@[i] as nat == m;
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i
                == 8 || i == 9 || i == 10 || i == 11 || i == 12 || i == 13 || i == 14 || i == 15
                || i == 16 || i == 17 || i == 18);
        }
    }
}

/// MSR policy `set`, of MSRs that hv can handle, is valid as far as fast paths go exactly when it
/// holds the hypercall page's two MSRs together or neither, and holds them only where hv has fast
/// path 0: the other fast paths with MSRs have none that hv can handle yet, and the hypercall page
/// needs no APIC.
pub(super) proof fn lemma_msr_policy_valid(s: State, p: PartitionId, set: Set<nat>)
    requires
        set.subset_of(handleable_msrs()),
    ensures
        msr_policy_valid(s, p, set) == ({
            let id = set.contains(MSR_GUEST_OS_ID as nat);
            let page = set.contains(MSR_HYPERCALL as nat);
            id == page && (id ==> has(s.platform, 0))
        }),
{
    let page_msrs = HYPERCALL_PAGE_MSRS@.map_values(|m: u32| m as nat);
    page_msrs.to_set_ensures();
    assert(page_msrs[0] == MSR_GUEST_OS_ID as nat && page_msrs[1] == MSR_HYPERCALL as nat);
    assert forall|m: nat| #[trigger]
        msrs(0).contains(m) <==> (m == MSR_GUEST_OS_ID as nat || m == MSR_HYPERCALL as nat) by {
        if msrs(0).contains(m) {
            let i = choose|i: int| 0 <= i < page_msrs.len() && page_msrs[i] == m;
            assert(i == 0 || i == 1);
        }
    }
    lemma_time_msrs_unhandled(set);
    assert(count() == 5);
    assert(!needs_apic(0)) by {
        assert(!FAST_PATH_NEEDS_APIC@[0]);
    }
    let id = set.contains(MSR_GUEST_OS_ID as nat);
    let page = set.contains(MSR_HYPERCALL as nat);
    if msr_policy_valid(s, p, set) {
        if id != page {
            assert(!msrs(0).disjoint(set) && !msrs(0).subset_of(set));
        }
        if id {
            assert(!msrs(0).disjoint(set));
        }
    } else {
        if id == page && (id ==> has(s.platform, 0)) {
            assert forall|f: nat| f < count() implies #[trigger] msrs(f).disjoint(set) || msrs(
                f,
            ).subset_of(set) by {
                if f == 0 && id {
                    assert(msrs(0).subset_of(set));
                }
            }
        }
    }
}

/// SetHypercallPolicy with no code is valid for child `p` in setup, and keeps the state if the
/// child's policy is the empty one.
pub(super) proof fn lemma_hypercall_policy_kept(s: State, p: PartitionId)
    requires
        in_setup(s, p),
        s.partitions[p].hypercall_policy == Set::<nat>::empty(),
    ensures
        valid(s, Call::SetHypercallPolicy { partition: p, codes: Set::empty() }),
        set_hypercall_policy(s, p, Set::empty()) == s,
{
    assert forall|f: nat| #[trigger] calls(f).disjoint(Set::<nat>::empty()) by {}
    assert(Partition { hypercall_policy: Set::empty(), ..s.partitions[p] } == s.partitions[p]);
    assert(s.partitions.insert(p, s.partitions[p]) =~= s.partitions);
}

} // verus!
