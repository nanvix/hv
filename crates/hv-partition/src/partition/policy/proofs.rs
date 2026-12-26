// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::policy::{
    FAST_PATH_NEEDS_APIC, HYPERCALL_PAGE_MSRS, MSR_GUEST_OS_ID, MSR_HYPERCALL, MSR_REFERENCE_TSC,
    MSR_TIME_REF_COUNT, MSR_TSC_FREQUENCY, MSR_VP_INDEX, MTRR_MSRS, REFERENCE_TIME_MSRS,
    VP_INDEX_MSRS,
};
use hv_abi_verus::tlfs::REFERENCE_TIME_HZ;
use hv_spec::hypercall::fast_path::proofs::lemma_mtrr_msrs;
use hv_spec::hypercall::fast_path::{
    calls, count, fast_msrs, has, hypercall_policy_valid, msr_policy_valid, msrs, needs_apic,
    supported,
};
use hv_spec::hypercall::partition::{in_setup, set_hypercall_policy, set_msr_policy};
use hv_spec::hypercall::{Call, valid};
use hv_spec::prim::*;
use hv_spec::state::{Partition, Policy, State};
use vstd::arithmetic::power2::lemma2_to64;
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

/// The codes of `codes` hold code `k`.
pub(super) proof fn lemma_code_set_holds(codes: Seq<u16>, k: int)
    requires
        0 <= k < codes.len(),
    ensures
        code_set(codes).contains(codes[k] as nat),
    decreases codes.len(),
{
    if k < codes.len() - 1 {
        assert(codes.drop_last()[k] == codes[k]);
        lemma_code_set_holds(codes.drop_last(), k);
    }
}

/// Hypercall policy `codes` is valid for child `p` exactly when it's none, or the remote TLB
/// flush's calls where hv has fast path 1: those are the only calls of a fast path that hv can
/// have, for a TSC of `hz` Hz (`lemma_has`), and fast path 1 needs no APIC.
pub(super) proof fn lemma_hypercall_policy_valid(s: State, p: PartitionId, codes: Seq<u16>, hz: nat)
    requires
        s.platform.fast_paths == fast_paths_at(hz),
    ensures
        hypercall_policy_valid(s, p, code_set(codes)) == (codes.len() == 0 || code_set(codes)
            == calls(1) && has(s.platform, 1)),
{
    let set = code_set(codes);
    hv_spec::hypercall::fast_path::proofs::lemma_flush_calls();
    lemma_has(s, hz, 2);
    assert(!needs_apic(1)) by {
        assert(!FAST_PATH_NEEDS_APIC@[1]);
    }
    assert forall|f: nat| f != 1 && f != 2 implies #[trigger] calls(f) =~= Set::<nat>::empty() by {}
    if codes.len() > 0 {
        assert(set.contains(codes.last() as nat));
    }
    if hypercall_policy_valid(s, p, set) && codes.len() > 0 {
        // Each code is a call of a fast path that hv has: fast path 1's.
        assert forall|c: nat| set.contains(c) implies #[trigger] calls(1).contains(c) by {
            let f = choose|f: nat| has(s.platform, f) && #[trigger] calls(f).contains(c);
            assert(f == 1);
        }
        let f = choose|f: nat|
            has(s.platform, f) && #[trigger] calls(f).contains(codes.last() as nat);
        assert(f == 1);
        assert(!calls(1).disjoint(set));
        assert(set =~= calls(1));
    } else if codes.len() == 0 || set == calls(1) && has(s.platform, 1) {
        assert(count() == 6);
        assert forall|c: nat| #[trigger] set.contains(c) implies exists|f: nat|
            has(s.platform, f) && #[trigger] calls(f).contains(c) by {
            assert(calls(1).contains(c));
        }
        assert forall|f: nat| f < count() implies #[trigger] calls(f).disjoint(set) || calls(
            f,
        ).subset_of(set) by {
            if f == 2 {
                assert(calls(2).disjoint(set));
            }
        }
        assert forall|f: nat| f < count() && !#[trigger] calls(f).disjoint(set) implies supported(
            s.partitions[p],
            f,
        ) by {
            if f == 2 {
                assert(calls(2).disjoint(set));
            }
        }
    }
}

/// hv has fast path `f` on a platform with the fast paths of a TSC of `hz` Hz (`fast_paths_at`)
/// exactly when `f` is the hypercall page, 0, the remote TLB flush, 1, the VP index, 3, reference
/// time, 4, where the TSC runs faster than 10 MHz, or the MTRRs, 5.
pub(super) proof fn lemma_has(s: State, hz: nat, f: nat)
    requires
        s.platform.fast_paths == fast_paths_at(hz),
    ensures
        has(s.platform, f) == (f == 0 || f == 1 || f == 3 || f == 4 && hz > REFERENCE_TIME_HZ as nat
            || f == 5),
{
    lemma2_to64();
    assert(count() == 6);
    let x = s.platform.fast_paths;
    if f == 1 {
        assert(x / 2 % 2 == 1);
    } else if f == 2 {
        assert(x / 4 % 2 == 0);
    } else if f == 4 {
        assert(x / 16 % 2 == if hz > REFERENCE_TIME_HZ as nat {
            1nat
        } else {
            0
        });
    } else if f == 5 {
        assert(x / 32 % 2 == 1);
    }
}

/// hv has fast paths 0, 1, 3, 4, and 5 on a platform whose fast paths are `x` exactly when `x` sets
/// their bits.
pub(super) proof fn lemma_has_bits(s: State, x: u64)
    requires
        s.platform.fast_paths == x as nat,
    ensures
        has(s.platform, 0) == (x & 1 != 0),
        has(s.platform, 1) == (x & 2 != 0),
        has(s.platform, 3) == (x & 8 != 0),
        has(s.platform, 4) == (x & 0x10 != 0),
        has(s.platform, 5) == (x & 0x20 != 0),
{
    lemma2_to64();
    assert(count() == 6);
    assert((x & 1 != 0) == (x % 2 == 1)) by (bit_vector);
    assert((x & 2 != 0) == ((x / 2) % 2 == 1)) by (bit_vector);
    assert((x & 8 != 0) == ((x / 8) % 2 == 1)) by (bit_vector);
    assert((x & 0x10 != 0) == ((x / 16) % 2 == 1)) by (bit_vector);
    assert((x & 0x20 != 0) == ((x / 32) % 2 == 1)) by (bit_vector);
}

/// Fast path `f`'s synthetic MSRs are the two of its hv-abi list, `pair`.
pub(in crate::partition) proof fn lemma_msr_pair(f: nat, pair: [u32; 2])
    requires
        msrs(f) == pair@.map_values(|m: u32| m as nat).to_set(),
    ensures
        forall|m: nat| #[trigger]
            msrs(f).contains(m) <==> (m == pair@[0] as nat || m == pair@[1] as nat),
{
    let list = pair@.map_values(|m: u32| m as nat);
    list.to_set_ensures();
    assert forall|m: nat| #[trigger]
        msrs(f).contains(m) <==> (m == pair@[0] as nat || m == pair@[1] as nat) by {
        if msrs(f).contains(m) {
            let i = choose|i: int| 0 <= i < list.len() && list[i] == m;
            assert(i == 0 || i == 1);
        }
        assert(list[0] == pair@[0] as nat && list[1] == pair@[1] as nat);
    }
}

/// MSR policy `set` is valid as far as fast paths go exactly when it holds each fast path's MSRs
/// together or none of them, the hypercall page's two, the VP index's two, reference time's two,
/// and the MTRRs' (fast path 5), and holds them only where hv has the fast path. The other fast
/// paths have no MSRs, and none of these needs an APIC.
pub(super) proof fn lemma_msr_policy_valid(s: State, p: PartitionId, set: Set<nat>)
    ensures
        msr_policy_valid(s, p, set) == ({
            let id = set.contains(MSR_GUEST_OS_ID as nat);
            let index = set.contains(MSR_VP_INDEX as nat);
            let counter = set.contains(MSR_TIME_REF_COUNT as nat);
            &&& id == set.contains(MSR_HYPERCALL as nat)
            &&& index == set.contains(MSR_TSC_FREQUENCY as nat)
            &&& counter == set.contains(MSR_REFERENCE_TSC as nat)
            &&& fast_msrs(5).disjoint(set) || fast_msrs(5).subset_of(set)
            &&& id ==> has(s.platform, 0)
            &&& index ==> has(s.platform, 3)
            &&& counter ==> has(s.platform, 4)
            &&& !fast_msrs(5).disjoint(set) ==> has(s.platform, 5)
        }),
{
    reveal(fast_msrs);
    lemma_msr_pair(0, HYPERCALL_PAGE_MSRS);
    lemma_msr_pair(3, VP_INDEX_MSRS);
    lemma_msr_pair(4, REFERENCE_TIME_MSRS);
    assert(count() == 6);
    assert(!needs_apic(0) && !needs_apic(3) && !needs_apic(4) && !needs_apic(5)) by {
        assert(!FAST_PATH_NEEDS_APIC@[0] && !FAST_PATH_NEEDS_APIC@[3] && !FAST_PATH_NEEDS_APIC@[4]
            && !FAST_PATH_NEEDS_APIC@[5]);
    }
    let (id, page) = (set.contains(MSR_GUEST_OS_ID as nat), set.contains(MSR_HYPERCALL as nat));
    let (index, frequency) = (
        set.contains(MSR_VP_INDEX as nat),
        set.contains(MSR_TSC_FREQUENCY as nat),
    );
    let (counter, tsc) = (
        set.contains(MSR_TIME_REF_COUNT as nat),
        set.contains(MSR_REFERENCE_TSC as nat),
    );
    let (none, all) = (fast_msrs(5).disjoint(set), fast_msrs(5).subset_of(set));
    if msr_policy_valid(s, p, set) {
        if id != page {
            assert(!fast_msrs(0).disjoint(set) && !fast_msrs(0).subset_of(set));
        }
        if index != frequency {
            assert(!fast_msrs(3).disjoint(set) && !fast_msrs(3).subset_of(set));
        }
        if counter != tsc {
            assert(!fast_msrs(4).disjoint(set) && !fast_msrs(4).subset_of(set));
        }
        assert(none || all);
        if id {
            assert(!fast_msrs(0).disjoint(set));
        }
        if index {
            assert(!fast_msrs(3).disjoint(set));
        }
        if counter {
            assert(!fast_msrs(4).disjoint(set));
        }
    } else if id == page && index == frequency && counter == tsc && (none || all) && (id ==> has(
        s.platform,
        0,
    )) && (index ==> has(s.platform, 3)) && (counter ==> has(s.platform, 4)) && (!none ==> has(
        s.platform,
        5,
    )) {
        assert forall|f: nat| f < count() implies #[trigger] fast_msrs(f).disjoint(set)
            || fast_msrs(f).subset_of(set) by {
            if f == 0 && id {
                assert(fast_msrs(0).subset_of(set));
            }
            if f == 3 && index {
                assert(fast_msrs(3).subset_of(set));
            }
            if f == 4 && counter {
                assert(fast_msrs(4).subset_of(set));
            }
        }
        assert forall|f: nat| f < count() && !#[trigger] fast_msrs(f).disjoint(set) implies has(
            s.platform,
            f,
        ) && supported(s.partitions[p], f) by {
            if f == 0 {
                assert(id || page);
            } else if f == 3 {
                assert(index || frequency);
            } else if f == 4 {
                assert(counter || tsc);
            }
        }
    }
}

/// Fast path 5's MSRs meet `set` exactly when one of its hv-abi list, `MTRR_MSRS`, is in `set`,
/// and are all in `set` exactly when each one of the list is.
pub(super) proof fn lemma_mtrrs_held(set: Set<nat>)
    ensures
        !fast_msrs(5).disjoint(set) == exists|j: int|
            0 <= j < MTRR_MSRS@.len() && #[trigger] set.contains(MTRR_MSRS@[j] as nat),
        fast_msrs(5).subset_of(set) == forall|j: int|
            0 <= j < MTRR_MSRS@.len() ==> #[trigger] set.contains(MTRR_MSRS@[j] as nat),
{
    lemma_mtrr_msrs();
    if exists|j: int| 0 <= j < MTRR_MSRS@.len() && #[trigger] set.contains(MTRR_MSRS@[j] as nat) {
        let j = choose|j: int|
            0 <= j < MTRR_MSRS@.len() && #[trigger] set.contains(MTRR_MSRS@[j] as nat);
        assert(fast_msrs(5).contains(MTRR_MSRS@[j] as nat));
    }
    if !fast_msrs(5).disjoint(set) {
        let m = choose|m: nat| fast_msrs(5).contains(m) && #[trigger] set.contains(m);
        let j = choose|j: int| 0 <= j < MTRR_MSRS@.len() && MTRR_MSRS@[j] as nat == m;
        assert(set.contains(MTRR_MSRS@[j] as nat));
    }
    if forall|j: int| 0 <= j < MTRR_MSRS@.len() ==> #[trigger] set.contains(MTRR_MSRS@[j] as nat) {
        assert forall|m: nat| #[trigger] fast_msrs(5).contains(m) implies set.contains(m) by {
            let j = choose|j: int| 0 <= j < MTRR_MSRS@.len() && MTRR_MSRS@[j] as nat == m;
            assert(set.contains(MTRR_MSRS@[j] as nat));
        }
    }
}

/// A table whose child `p` has the remote TLB flush's calls or none as its hypercall policy,
/// `codes`, and changes nothing else, refines the state after SetHypercallPolicy.
pub(super) proof fn lemma_hypercall_policy<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    codes: Set<nat>,
)
    requires
        before.refines(pre),
        before.live(p),
        after == (Partitions { children: after.children, ..before }),
        after.children@ == before.children@.update(p as int, after.children@[p as int]),
        counted(after.children@),
        after.live(p),
        after.child(p) == (Child { flush: after.child(p).flush, ..before.child(p) }),
        codes == if after.child(p).flush {
            calls(1)
        } else {
            Set::<nat>::empty()
        },
        after.caches_safe(),
    ensures
        after.refines(set_hypercall_policy(pre, p, codes)),
{
    let post = set_hypercall_policy(pre, p, codes);
    assert(pre.partitions[p] == before.child_view(p));
    assert forall|q: PartitionId| #[trigger] after.live(q) == before.live(q) by {}
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        assert(before.vps.phase(q) == before.phase(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        if q != p {
            assert(after.child(q) == before.child(q));
        }
    }
}

} // verus!
