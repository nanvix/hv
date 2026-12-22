// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::reg;
use hv_spec::hypercall::vp::proofs::cpuid::lemma_cpuid_allowed_in;
use hv_spec::hypercall::vp::{cpuid_allowed, cpuid_allowed_in, cpuid_reset_regs, set_cpuid};
use hv_spec::hypercall::{Call, valid};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::{CpuidKey, State, Vp};
use vstd::prelude::*;

use super::super::super::proofs::lemma_retabled_hides;
use super::super::super::spec::*;
use super::super::spec::cpuid_reason;
use super::*;
use crate::ports::spec::{cpuid_of, pool_of, retabled, stage_b};
use crate::ports::vps::CpuidEntry;

verus! {

/// Of entries with distinct keys, entry `k` gives its key's results.
pub(super) proof fn lemma_cpuid_of_entry(entries: Seq<CpuidEntry>, k: int)
    requires
        0 <= k < entries.len(),
        forall|a: int, b: int|
            #![trigger entries[a], entries[b]]
            0 <= a < b < entries.len() ==> entries[a]@.0 != entries[b]@.0,
    ensures
        cpuid_of(entries).contains_key(entries[k]@.0),
        cpuid_of(entries)[entries[k]@.0] == entries[k]@.1,
    decreases entries.len(),
{
    let rest = entries.drop_last();
    assert(entries.last() == entries[entries.len() - 1]);
    if k < entries.len() - 1 {
        assert(rest[k] == entries[k]);
        assert forall|a: int, b: int|
            #![trigger rest[a], rest[b]]
            0 <= a < b < rest.len() implies rest[a]@.0 != rest[b]@.0 by {
            assert(rest[a] == entries[a] && rest[b] == entries[b]);
        }
        lemma_cpuid_of_entry(rest, k);
    }
}

/// A key that the entries give has an entry, `k`, that gives its results.
pub(super) proof fn lemma_cpuid_of_key(entries: Seq<CpuidEntry>, key: CpuidKey) -> (k: int)
    requires
        cpuid_of(entries).contains_key(key),
    ensures
        0 <= k < entries.len(),
        entries[k]@.0 == key,
        cpuid_of(entries)[key] == entries[k]@.1,
    decreases entries.len(),
{
    let rest = entries.drop_last();
    assert(entries.last() == entries[entries.len() - 1]);
    if entries.last()@.0 == key {
        (entries.len() - 1) as int
    } else {
        let k = lemma_cpuid_of_key(rest, key);
        assert(rest[k] == entries[k]);
        k
    }
}

/// SetVpCpuid isn't valid with an entry that hv doesn't accept in the VP's partition.
pub(super) proof fn lemma_cpuid_refused(
    s: State,
    v: VpRef,
    table: Map<CpuidKey, (nat, nat, nat, nat)>,
    key: CpuidKey,
)
    requires
        table.contains_key(key),
        !cpuid_allowed_in(s.partitions[v.partition].apic, key, table[key]),
    ensures
        !valid(s, Call::SetVpCpuid { vp: v, entries: table }),
{
    let call = Call::SetVpCpuid { vp: v, entries: table };
    if valid(s, call) {
        assert(call->entries == table);
        assert(call->entries.contains_key(key));
    }
}

/// After `k` entries that hv accepts in a partition of stage `apic`, the reason for the entries
/// that it refuses is the one from the `k`-th entry on.
pub(super) proof fn lemma_cpuid_reason(apic: bool, entries: Seq<CpuidEntry>, k: nat)
    requires
        k <= entries.len(),
        forall|j: int|
            0 <= j < k ==> cpuid_allowed_in(apic, #[trigger] entries[j]@.0, entries[j]@.1),
    ensures
        cpuid_reason(apic, entries, 0) == cpuid_reason(apic, entries, k),
    decreases k,
{
    if k > 0 {
        lemma_cpuid_reason(apic, entries, (k - 1) as nat);
        assert(cpuid_allowed_in(apic, entries[k - 1]@.0, entries[k - 1]@.1));
    }
}

/// Entries that hv accepts in a partition of stage `apic` give a table whose every result it
/// accepts there, and the VP port accepts too (`cpuid_allowed`).
pub(super) proof fn lemma_cpuid_accepted(apic: bool, entries: Seq<CpuidEntry>)
    requires
        forall|j: int|
            0 <= j < entries.len() ==> cpuid_allowed_in(
                apic,
                #[trigger] entries[j]@.0,
                entries[j]@.1,
            ),
    ensures
        forall|key: CpuidKey| #[trigger]
            cpuid_of(entries).contains_key(key) ==> cpuid_allowed_in(
                apic,
                key,
                cpuid_of(entries)[key],
            ) && cpuid_allowed(key, cpuid_of(entries)[key]),
{
    assert forall|key: CpuidKey| #[trigger]
        cpuid_of(entries).contains_key(key) implies cpuid_allowed_in(
        apic,
        key,
        cpuid_of(entries)[key],
    ) && cpuid_allowed(key, cpuid_of(entries)[key]) by {
        let j = lemma_cpuid_of_key(entries, key);
        lemma_cpuid_allowed_in(apic, key, cpuid_of(entries)[key]);
    }
}

/// A table whose VP directory merged `table` into VP `v`'s CPUID table, whose records took free
/// pool frames for it, refines the state after SetVpCpuid, once those frames are counted.
pub(super) proof fn lemma_cpuid<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    v: VpRef,
    table: Map<CpuidKey, (nat, nat, nat, nat)>,
)
    requires
        before.refines(pre),
        inv(pre),
        before.live(v.partition),
        before.vps.vps(v.partition).contains_key(v.index),
        after == (Partitions { frames: after.frames, vps: after.vps, ..before }),
        after.frames.wf(),
        after.vps.wf(),
        after.vps.cpus() == before.vps.cpus(),
        after.vps.enterable() == before.vps.enterable(),
        after.vps.held() == before.vps.held(),
        forall|q: nat| #[trigger] after.vps.phase(q) == before.vps.phase(q),
        forall|q: nat| q != v.partition ==> #[trigger] after.vps.vps(q) == before.vps.vps(q),
        forall|q: nat|
            q != v.partition ==> #[trigger] after.vps.metadata(q) == before.vps.metadata(q),
        forall|q: nat| #[trigger] after.vps.tsc_offset(q) == before.vps.tsc_offset(q),
        forall|q: nat| #[trigger] after.vps.msrs(q) == before.vps.msrs(q),
        forall|q: nat| #[trigger] after.vps.hypercall_page(q) == before.vps.hypercall_page(q),
        ({
            let vp = before.vps.vps(v.partition)[v.index];
            let cpuid = vp.cpuid.union_prefer_right(table);
            let regs = vp.regs.remove_keys(cpuid_reset_regs(vp.cpuid, cpuid));
            after.vps.vps(v.partition) == before.vps.vps(v.partition).insert(
                v.index,
                Vp { cpuid, regs, ..vp },
            )
        }),
        before.vps.metadata(v.partition) <= after.vps.metadata(v.partition),
        retabled(
            before.frames@,
            after.frames@,
            v.partition,
            before.vps.metadata(v.partition),
            after.vps.metadata(v.partition),
        ),
    ensures
        pool_moves(
            set_cpuid(pre, v, table),
            State { frames: after.frames@, ..set_cpuid(pre, v, table) },
        ),
        after.refines(State { frames: after.frames@, ..set_cpuid(pre, v, table) }),
        crate::partition::o1::call::kept(after, before),
{
    crate::partition::o1::call::lemma_kept_root(before, after);
    let p = v.partition;
    let merged = set_cpuid(pre, v, table);
    let post = State { frames: after.frames@, ..merged };
    let tables = before.child(p).space.tables();
    let from = before.vps.metadata(p);
    let to = after.vps.metadata(p);
    assert(pool_of(before.frames@, p) == tables + from);
    assert(pre.partitions[p] == before.child_view(p));
    lemma_retabled_hides(before, after, p, from, to);
    assert forall|f: Frame| #[trigger] to.contains(f) && !from.contains(f) implies !pool_of(
        before.frames@,
        p,
    ).contains(f) by {}
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
        assert forall|f: Frame| #[trigger]
            pool_of(after.frames@, q).contains(f) == (if q == p {
                tables.contains(f) || to.contains(f)
            } else {
                pool_of(before.frames@, q).contains(f)
            }) by {
            if tables.contains(f) || from.contains(f) {
                assert(pool_of(before.frames@, p).contains(f));
            }
            if pool_of(after.frames@, q).contains(f) && !(to.contains(f) && !from.contains(f)) {
                assert(after.frames@[f] == before.frames@[f]);
                assert(pool_of(before.frames@, q).contains(f));
            }
        }
        if q == p {
            assert(pool_of(after.frames@, q) =~= tables + to);
        } else {
            assert(pool_of(after.frames@, q) =~= pool_of(before.frames@, q));
        }
    }
    assert forall|f: Frame| tables.contains(f) implies !to.contains(f) by {
        assert(pool_of(before.frames@, p).contains(f));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        assert(before.vps.phase(q) == before.phase(q));
    }
    assert(after.vps.vps(p).dom() =~= before.vps.vps(p).dom());
    assert forall|q: PartitionId|
        #![trigger after.vps.vps(q)]
        after.vps.vps(q).is_empty() implies after.vps.metadata(q).is_empty() by {
        if q == p {
            assert(after.vps.vps(q).contains_key(v.index));
        }
    }
    assert forall|q: PartitionId| #![trigger after.vps.vps(q)] !after.live(q) implies after.vps.vps(
        q,
    ).is_empty() by {
        assert(!before.live(q));
    }
    // A CPUID table's change resets only XSAVE state and XFEM, neither of which marks a stage B
    // VP (`ports::spec::stage_b`).
    assert forall|q: PartitionId, i: nat|
        #![trigger after.vps.vps(q)[i]]
        after.vps.vps(q).contains_key(i) implies after.vps.vps(q)[i].run is Idle && stage_b(
        after.vps.vps(q)[i],
    ) == after.child(q).apic by {
        if q != p || i != v.index {
            assert(before.vps.vps(q)[i] == after.vps.vps(q)[i]);
        } else {
            let vp = before.vps.vps(p)[v.index];
            let reset = cpuid_reset_regs(vp.cpuid, vp.cpuid.union_prefer_right(table));
            reveal(cpuid_reset_regs);
            assert(!reset.contains(reg(name::APIC_BASE)) && !reset.contains(
                reg(name::INITIAL_APIC_ID),
            ));
        }
    }
    assert forall|q: PartitionId|
        #![trigger after.vps.tsc_offset(q)]
        after.live(q) implies after.vps.tsc_offset(q) == tsc_offset_of(
        after.child(q).tsc_offset,
    ) by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        if q == p {
            assert(post.partitions[q].vps =~= after.vps.vps(q));
        }
    }
    assert(post.frames.dom() =~= merged.frames.dom());
    assert forall|f: Frame| #[trigger]
        post.frames.contains_key(f) && post.frames[f] != merged.frames[f] implies {
        &&& merged.frames[f] is HvPool
        &&& post.frames[f] is HvPool
        &&& merged.frames[f]->user is Some ==> merged.partitions.contains_key(
            merged.frames[f]->user->0,
        )
        &&& post.frames[f]->user is Some ==> merged.partitions.contains_key(post.frames[f]->user->0)
    } by {
        assert(after.frames@[f] != before.frames@[f]);
    }
    crate::partition::coverage::lemma_covers_kept(before, after);
    crate::partition::pool_side::lemma_taken(before, after, pre);
    crate::partition::o1::table::lemma_discs_kept(before, after);
    crate::partition::o1::release::lemma_unreached_kept(before, after);
    crate::partition::o1::drops::lemma_drops_kept(before, after);
}

} // verus!
