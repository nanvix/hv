// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::policy::{HYPERCALL_PAGE_MSRS, REFERENCE_TIME_MSRS, VP_INDEX_MSRS};

use super::*;
use crate::hypercall::fast_path::{count, fast_msrs};
use crate::invariant::*;
use crate::state::proofs::*;

verus! {

/// MSR `m` is one that hv can handle for a child exactly when hv-abi's list holds it.
pub proof fn lemma_handleable_msrs(m: nat)
    ensures
        handleable_msrs().contains(m) <==> exists|i: int|
            0 <= i < HANDLEABLE_MSRS@.len() && #[trigger] HANDLEABLE_MSRS@[i] as nat == m,
{
    reveal(handleable_msrs);
    let msrs = HANDLEABLE_MSRS@.map_values(|m: u32| m as nat);
    msrs.to_set_ensures();
    if handleable_msrs().contains(m) {
        let i = choose|i: int| 0 <= i < msrs.len() && msrs[i] == m;
        assert(HANDLEABLE_MSRS@[i] as nat == m);
    }
    if exists|i: int|
        0 <= i < HANDLEABLE_MSRS@.len() && #[trigger] HANDLEABLE_MSRS@[i] as nat == m {
        let i = choose|i: int|
            0 <= i < HANDLEABLE_MSRS@.len() && #[trigger] HANDLEABLE_MSRS@[i] as nat == m;
        assert(msrs[i] == m);
    }
}

/// hv-abi's list names each MSR once. It's vstd's `no_duplicates`, unfolded, since naming that
/// function in this module makes the module's other proofs fail. The list's first 23, v0's
/// handleable MSRs and the synthetic fast paths', differ pairwise; fast path 5's 30, after them,
/// rise strictly (`lemma_rising`); and none of the first 23 is one of those (`mtrr_value`).
pub proof fn lemma_handleable_msrs_distinct()
    ensures
        forall|i: int, j: int|
            0 <= i < HANDLEABLE_MSRS@.len() && 0 <= j < HANDLEABLE_MSRS@.len()
                && #[trigger] HANDLEABLE_MSRS@[i] == #[trigger] HANDLEABLE_MSRS@[j] ==> i == j,
{
    let s = HANDLEABLE_MSRS@;
    assert forall|k: int| 23 <= k < 52 implies #[trigger] rises_at(s, k) by {
        assert(k == 23 || k == 24 || k == 25 || k == 26 || k == 27 || k == 28 || k == 29 || k == 30
            || k == 31 || k == 32 || k == 33 || k == 34 || k == 35 || k == 36 || k == 37 || k == 38
            || k == 39 || k == 40 || k == 41 || k == 42 || k == 43 || k == 44 || k == 45 || k == 46
            || k == 47 || k == 48 || k == 49 || k == 50 || k == 51);
    }
    lemma_rising(s, 23, 53);
    assert forall|k: int| 0 <= k < 53 implies (#[trigger] mtrr_value(s[k]) <==> k >= 23) by {
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5 || k == 6 || k == 7 || k
            == 8 || k == 9 || k == 10 || k == 11 || k == 12 || k == 13 || k == 14 || k == 15 || k
            == 16 || k == 17 || k == 18 || k == 19 || k == 20 || k == 21 || k == 22 || k >= 23);
        if k >= 23 {
            assert(k == 23 || k == 24 || k == 25 || k == 26 || k == 27 || k == 28 || k == 29 || k
                == 30 || k == 31 || k == 32 || k == 33 || k == 34 || k == 35 || k == 36 || k == 37
                || k == 38 || k == 39 || k == 40 || k == 41 || k == 42 || k == 43 || k == 44 || k
                == 45 || k == 46 || k == 47 || k == 48 || k == 49 || k == 50 || k == 51 || k == 52);
        }
    }
    assert forall|i: int, j: int|
        0 <= i < s.len() && 0 <= j < s.len() && #[trigger] s[i] == #[trigger] s[j] implies i
        == j by {
        if i < 23 && j < 23 {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i
                == 8 || i == 9 || i == 10 || i == 11 || i == 12 || i == 13 || i == 14 || i == 15
                || i == 16 || i == 17 || i == 18 || i == 19 || i == 20 || i == 21 || i == 22);
            assert(j == 0 || j == 1 || j == 2 || j == 3 || j == 4 || j == 5 || j == 6 || j == 7 || j
                == 8 || j == 9 || j == 10 || j == 11 || j == 12 || j == 13 || j == 14 || j == 15
                || j == 16 || j == 17 || j == 18 || j == 19 || j == 20 || j == 21 || j == 22);
        } else if i >= 23 && j >= 23 {
            assert(i < j ==> s[i] < s[j]);
            assert(j < i ==> s[j] < s[i]);
        } else {
            assert(mtrr_value(s[i]) != mtrr_value(s[j]));
        }
    }
}

/// Fast path 5's MSRs, by value: `IA32_MTRRCAP`, the 8 variable ranges' bases and masks, the 11
/// fixed ranges, `IA32_MTRR_DEF_TYPE`, and `SYSCFG`.
spec fn mtrr_value(m: u32) -> bool {
    ||| m == 0xfe || 0x200 <= m <= 0x20f || m == 0x250 || m == 0x258 || m == 0x259
    ||| 0x268 <= m <= 0x26f || m == 0x2ff || m == 0xc001_0010
}

/// `s`'s element at `k` is below the next one. It's the step that `lemma_rising` takes, whose
/// quantifier it triggers without the matching loop that `s[k]` and `s[k + 1]` would make.
spec fn rises_at(s: Seq<u32>, k: int) -> bool {
    s[k] < s[k + 1]
}

/// `s` rises strictly from index `lo` to `hi`, step by step (`rises_at`), so each element there is
/// below every later one.
proof fn lemma_rising(s: Seq<u32>, lo: int, hi: int)
    requires
        0 <= lo <= hi <= s.len(),
        forall|k: int| lo <= k < hi - 1 ==> #[trigger] rises_at(s, k),
    ensures
        forall|a: int, b: int| lo <= a < b < hi ==> #[trigger] s[a] < #[trigger] s[b],
    decreases hi - lo,
{
    if lo < hi {
        lemma_rising(s, lo + 1, hi);
        assert forall|a: int, b: int| lo <= a < b < hi implies #[trigger] s[a]
            < #[trigger] s[b] by {
            if a == lo {
                assert(rises_at(s, lo));
            }
        }
    }
}

/// A new child's MSR policy holds only MSRs that hv can handle.
pub proof fn lemma_default_msrs()
    ensures
        handleable(default_msrs()),
{
    reveal(default_msrs);
    reveal(handleable);
    assert forall|m: nat| default_msrs().contains(m) implies handleable_msrs().contains(m) by {}
}

/// A new child's MSR policy holds none of the hypervisor range's MSRs, the synthetic ones, which a
/// VMM opts into with the fast paths that they belong to. It's what hv-vp's `vps` proofs need of
/// the default, so that they don't reveal `default_msrs`.
pub proof fn lemma_default_msrs_hypervisor()
    ensures
        forall|m: nat|
            HYPERVISOR_MSRS.first as nat <= m <= HYPERVISOR_MSRS.last as nat
                ==> !#[trigger] default_msrs().contains(m),
{
    reveal(default_msrs);
}

/// A new child's MSR policy holds no fast path's MSRs, so a fast path is only ever one that a VMM
/// opts into. The synthetic fast paths' MSRs lie in the hypervisor range, which `default_msrs`
/// leaves out, and fast path 5's it leaves out by name. A later fast path whose MSRs join hv-abi's
/// list outside that range fails this until `default_msrs` leaves them out too.
pub proof fn lemma_default_msrs_no_fast_path()
    ensures
        forall|f: nat| f < count() ==> #[trigger] fast_msrs(f).disjoint(default_msrs()),
{
    reveal(default_msrs);
    reveal(fast_msrs);
    let page = HYPERCALL_PAGE_MSRS@.map_values(|m: u32| m as nat);
    let index = VP_INDEX_MSRS@.map_values(|m: u32| m as nat);
    let time = REFERENCE_TIME_MSRS@.map_values(|m: u32| m as nat);
    page.to_set_ensures();
    index.to_set_ensures();
    time.to_set_ensures();
    let held = default_msrs();
    assert forall|f: nat| f < count() implies #[trigger] fast_msrs(f).disjoint(held) by {
        assert forall|m: nat| #[trigger] fast_msrs(f).contains(m) implies !held.contains(m) by {
            if f == 0 || f == 3 || f == 4 {
                let list = if f == 0 {
                    page
                } else if f == 3 {
                    index
                } else {
                    time
                };
                let j = choose|j: int| 0 <= j < list.len() && list[j] == m;
                assert(j == 0 || j == 1);
            }
        }
    }
}

pub proof fn lemma_create(s: State, id: PartitionId, apic: bool)
    requires
        inv(s),
        unused(s, id),
        apic ==> s.platform.apic,
    ensures
        inv(create(s, id, apic)),
{
    let t = create(s, id, apic);
    lemma_default_msrs();
    lemma_shared_kept(s, t);
    lemma_run_pages_kept(s, t);
    // The new child maps nothing; the others keep their address spaces and frames.
    assert forall|q: PartitionId, g: Gfn|
        #![trigger t.aspace(q)[g]]
        t.is_child(q) && t.aspace(q).contains_key(g) implies s.is_child(q) && t.aspace(q)[g]
        == s.aspace(q)[g] by {
        assert(q != id);
    }
    // The new child has no large pages; the others keep theirs.
    assert forall|q: PartitionId, b: Gfn|
        t.is_child(q) && #[trigger] t.partitions[q].large.contains(b) implies large_mapped(
        t.aspace(q),
        b,
    ) by {
        assert(s.partitions[q].large.contains(b));
    }
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_kept(s, t);
    }
    assert forall|c: CpuId| #[trigger] s.cpus.contains_key(c) implies s.running(c).partition
        != id by {
        lemma_running(s, c);
    }
    assert forall|c: CpuId, e: TlbEntry|
        s.cpus.contains_key(c) && #[trigger] s.cpus[c].tlb.contains(e) implies e.partition
        != id by {}
}

pub proof fn lemma_delete(s: State, p: PartitionId)
    requires
        inv(s),
        deletable(s, p),
    ensures
        inv(delete(s, p)),
{
    let t = delete(s, p);
    assert(t.frames.dom() =~= s.frames.dom());
    lemma_root_kept(s, t.frames);
    lemma_run_pages_kept(s, t);
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_vps(s, t);
    }
    assert forall|g: Gfn| !#[trigger] s.aspace(p).contains_key(g) by {
        assert(!s.aspace(p).dom().contains(g));
    }
    assert forall|i: VpIndex| !#[trigger] s.partitions[p].vps.contains_key(i) by {
        assert(!s.partitions[p].vps.dom().contains(i));
    }
    assert forall|f: Frame| #[trigger] s.frames.contains_key(f) implies s.frames[f] != (
    FrameState::Shared { child: p }) by {
        if s.frames[f] == (FrameState::Shared { child: p }) {
            let g = choose|g: Gfn| #[trigger]
                s.aspace(p).contains_key(g) && s.aspace(p)[g].frame == f;
            assert(s.aspace(p).contains_key(g));
        }
    }
    lemma_shared_kept(s, t);
    assert forall|c: CpuId| #[trigger] s.cpus.contains_key(c) implies s.running(c).partition
        != p by {
        lemma_running(s, c);
    }
    assert(t.cpus.dom() =~= s.cpus.dom());
    assert forall|c: CpuId| #[trigger] t.cpus.contains_key(c) implies t.cpus[c].mode
        == s.cpus[c].mode by {}
    assert forall|c: CpuId, q: PartitionId|
        t.cpus.contains_key(c) implies #[trigger] t.cpus[c].flushed_gen(q) <= t.last_gen by {
        assert(s.cpus[c].flushed_gen(q) <= s.last_gen);
    }
    assert forall|c: CpuId, e: TlbEntry|
        t.cpus.contains_key(c) && #[trigger] t.cpus[c].tlb.contains(e) implies {
        &&& s.cpus[c].tlb.contains(e)
        &&& e.partition != p
        &&& t.tlb_current(e) == s.tlb_current(e)
        &&& t.cpus[c].flushed_gen(e.partition) == s.cpus[c].flushed_gen(e.partition)
    } by {}
    assert forall|r: IrqRoute| #[trigger] t.routes.contains(r) implies {
        &&& t.devices.contains_key(r.device)
        &&& t.has_vp(r.target)
        &&& t.device_owner(r.device) == r.target.partition
    } by {
        assert(s.partitions[r.target.partition].vps.contains_key(r.target.index));
        assert(s.domains.contains_key(s.devices[r.device]));
    }
    assert forall|v: VpRef, e: Event|
        t.has_vp(v) && #[trigger] t.vp(v).events.contains(e) implies t.permitted_source(
        v,
        e.source,
    ) by {
        if let IrqSource::Device { device } = e.source {
            assert(s.domains.contains_key(s.devices[device]));
        }
    }
    assert forall|e: IotlbEntry| #[trigger] t.iotlb.contains(e) implies t.iotlb_current(e) by {
        assert(s.domains[e.domain].map.contains_key(e.gfn));
        assert(s.aspace(s.domains[e.domain].owner).contains_key(e.gfn));
    }
    // A domain that stays has an owner that stays, with the same address space.
    assert forall|d: DomainId, g: Gfn|
        #![trigger t.domains[d].map.contains_key(g)]
        t.domains.contains_key(d) && t.domains[d].map.contains_key(g) implies {
        let a = t.aspace(t.domains[d].owner);
        &&& a.contains_key(g)
        &&& a[g].frame == t.domains[d].map[g].frame
        &&& t.domains[d].map[g].perms.within(a[g].perms)
    } by {
        assert(s.domains[d].map.contains_key(g));
        assert(t.aspace(t.domains[d].owner) == s.aspace(s.domains[d].owner));
    }
}

/// Configuring a child in setup (its properties, its policies, or its phase, as SetProperty,
/// SetMsrPolicy, SetHypercallPolicy, and FinalizePartition do) preserves the invariant, if it keeps
/// the partition's stage, and the MSR policy or sets one of MSRs that hv can handle.
pub proof fn lemma_configure(s: State, p: PartitionId, part: Partition)
    requires
        inv(s),
        in_setup(s, p),
        part.aspace == s.partitions[p].aspace,
        part.large == s.partitions[p].large,
        part.vps == s.partitions[p].vps,
        part.ept_gen == s.partitions[p].ept_gen,
        part.apic == s.partitions[p].apic,
        part.policy == s.partitions[p].policy || part.policy.msrs.subset_of(handleable_msrs()),
    ensures
        inv(s.with_partition(p, part)),
{
    let t = s.with_partition(p, part);
    if part.policy != s.partitions[p].policy {
        reveal(handleable);
    }
    assert(t.partitions.dom() =~= s.partitions.dom());
    lemma_shared_kept(s, t);
    lemma_run_pages_kept(s, t);
    crate::hypercall::memory::proofs::lemma_children_kept(s, t);
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_vps(s, t);
    }
}

} // verus!
