// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::{derived, vlapic_names};
use hv_spec::abi::{held, reg, register_value_valid, value_valid};
use hv_spec::env::{self, shut_run, vps_run};
use hv_spec::exit::time::{rate, tsc_page_mapped};
use hv_spec::exit::{is_sipi, page_mapped};
use hv_spec::hypercall::partition::tsc_offset_property;
use hv_spec::hypercall::vp::proofs::lemma_dispatch;
use hv_spec::hypercall::vp::timer_rate;
use hv_spec::hypercall::vp::{
    create, delete, dispatch, idle_child_vp, own_regs, page_registers, page_regs, page_regs_valid,
    set_page, set_state, tsc_register, values_valid,
};
use hv_spec::hypercall::{Call, output, valid};
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::proofs::lemma_vp_update;
use hv_spec::state::{Activity, Event, Partition, RunState, State, Vp};
use hv_spec::system::lock::{runs_lag, runs_settle};
use vstd::prelude::*;

use super::super::proofs::lemma_retabled_hides;
use super::super::spec::*;
use super::page::dirty_name;
use super::spec::{
    hold_failed, last, lists, names_of, only_vps, recorded, refreshed, reg_value, regs_of,
    set_registers, settable, state_out, targets_mapped, valid_all, written,
};
use super::*;
use crate::ports::spec::{apic_held, apic_name, apic_read, pool_of, retabled, stage_b};
use crate::ports::vps::from_child;

verus! {

/// The lock holder's table at the start of a register call. Only this slot and its VP directory
/// matter to the call; in particular, it need not unfold the refinement of EPTs and IOMMUs.
pub(super) proof fn lemma_register_slot<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(t: Partitions<A, S, E, I, V>, s: State, v: VpRef)
    requires
        t.refines(s),
    ensures
        t.wf(),
        t.frames.wf(),
        t.vps.wf(),
        t.vps.held() is None,
        s.frames == t.frames@,
        s.is_child(v.partition) == t.live(v.partition),
        t.live(v.partition) ==> {
            let p = v.partition;
            &&& p <= u16::MAX
            &&& s.partitions[p] == t.child_view(p)
            &&& t.vps.phase(p) == Some(t.child(p).phase@)
            &&& t.vps.tsc_offset(p) == tsc_offset_of(t.child(p).tsc_offset)
            &&& t.vps.vps(p).contains_key(v.index) ==> t.vps.vps(p)[v.index].run is Idle
        },
{
}

/// On a stage A child, validating the VP's values and the partition's page validates SetVpState;
/// the only result it may report is a TSC offset.
pub(super) proof fn lemma_set_call(s: State, v: VpRef, regs: Regs, activity: Activity, out: Output)
    requires
        idle_child_vp(s, v),
        !s.partitions[v.partition].apic,
        values_valid(s.vp(v), regs),
        page_regs_valid(s.partitions[v.partition], regs),
        if regs.contains_key(tsc_register()) {
            out is Value
        } else {
            out is None
        },
    ensures
        valid(s, Call::SetVpState { vp: v, regs, activity }),
        output(s, Call::SetVpState { vp: v, regs, activity }, out),
{
}

/// What GetVpState's output in `s`, `state_out(s, v, ids, dirty, tsc)`, holds for a name `n` of
/// `ids` that's v0's, one of the synthetic MSRs', for a stage B VP, one that only a stage B VP
/// has (`ports::spec::apic_name`), or, for a stage A one, one of the held events' (hv-spec's
/// `abi::held`): the TSC as `tsc`, the synthetic MSRs as the partition's, the held events' as the
/// VP's pending events give them, a register that a stage B VP's APIC side holds as hv-spec derives
/// it (`ports::spec::apic_read`), and any other register, the PIC origin among them, as the VP's,
/// with the register page's dirty fields over them. Those fields hold neither IA32_APIC_BASE nor
/// `InitialApicId`, and a stage B VP's reads derive its others.
pub(super) proof fn lemma_name_read<V: Vps>(
    s: State,
    v: VpRef,
    ids: Set<RegId>,
    dirty: Regs,
    tsc: int,
    n: RegId,
)
    requires
        tsc_register() == TSC as nat,
        ids.contains(n),
        V::known(n) || page_registers().contains(n) || apic_name(n) || (held::names().contains(n)
            && !s.partitions[v.partition].apic),
        s.partitions[v.partition].apic ==> stage_b(s.vp(v)),
        !dirty.contains_key(reg(name::APIC_BASE)),
        !dirty.contains_key(reg(name::INITIAL_APIC_ID)),
    ensures
        ({
            let page = s.partitions[v.partition].hypercall_page;
            reg_value::<V>(state_out(s, v, ids, dirty, tsc), n) == if n == TSC as nat {
                tsc
            } else if n == HYPERCALL as nat {
                page.msr as int
            } else if n == GUEST_OS_ID as nat {
                page.guest_os_id as int
            } else if n == REFERENCE_TSC as nat {
                page.reference_tsc as int
            } else if held::names().contains(n) {
                held::registers(s.vp(v).events)[n]
            } else if s.partitions[v.partition].apic && apic_held(n) {
                apic_read(s.vp(v), n)
            } else {
                reg_value::<V>(s.vp(v).regs.union_prefer_right(dirty), n)
            }
        }),
{
    V::lemma_known_pages();
    V::lemma_known_only();
    held::proofs::lemma_apart();
    assert(ids.disjoint(held::names()) ==> !held::names().contains(n));
    let own = if s.partitions[v.partition].apic {
        s.vp(v).regs.union_prefer_right(dirty).union_prefer_right(derived(s.vp(v)))
    } else {
        held::read(s.vp(v).regs.union_prefer_right(dirty), s.vp(v).events, ids)
    };
    let page = page_regs(s.partitions[v.partition]);
    if !ids.disjoint(page_registers()) {
        assert(!page.contains_key(n) ==> own.union_prefer_right(page).contains_key(n)
            == own.contains_key(n));
    }
}

/// The synthetic MSRs' registers of `regs`, which a VP may hold (hv-spec's `values_valid`), hold
/// 64-bit values: hv-spec's `registers::valid` takes any for them, but the hypercall MSR's with a
/// reserved bit.
pub(super) proof fn lemma_page_values(vp: Vp, regs: Regs)
    requires
        values_valid(vp, regs),
    ensures
        regs.contains_key(HYPERCALL as nat) ==> 0 <= regs[HYPERCALL as nat] <= u64::MAX as int,
        regs.contains_key(GUEST_OS_ID as nat) ==> 0 <= regs[GUEST_OS_ID as nat] <= u64::MAX as int,
        regs.contains_key(REFERENCE_TSC as nat) ==> 0 <= regs[REFERENCE_TSC as nat]
            <= u64::MAX as int,
{
    reveal(values_valid);
    reveal(register_value_valid);
    if regs.contains_key(HYPERCALL as nat) {
        assert(value_valid(vp, HYPERCALL as nat, regs[HYPERCALL as nat]));
    }
    if regs.contains_key(GUEST_OS_ID as nat) {
        assert(value_valid(vp, GUEST_OS_ID as nat, regs[GUEST_OS_ID as nat]));
    }
    if regs.contains_key(REFERENCE_TSC as nat) {
        assert(value_valid(vp, REFERENCE_TSC as nat, regs[REFERENCE_TSC as nat]));
    }
}

/// The write loop's optional interrupt state represents exactly the shadow that a dirty RIP clears.
/// With no input pairs, the loop writes just what the call takes from the register page.
pub(super) proof fn lemma_taken_written<V: Vps>(
    vp: Vp,
    dirty: Regs,
    shadow: Option<u128>,
    pairs: Regs,
)
    requires
        shadow is Some == dirty.contains_key(RIP as nat),
        shadow matches Some(value) ==> value as int == super::spec::without_shadow(
            reg_value::<V>(vp.regs, INTERRUPT_STATE as nat),
        ),
    ensures
        written(dirty, shadow, pairs) == taken::<V>(dirty, vp).union_prefer_right(pairs),
        written(dirty, shadow, Map::empty()) == taken::<V>(dirty, vp),
{
    assert(written(dirty, shadow, Map::empty()) =~= taken::<V>(dirty, vp));
}

/// Name `n`, one of the held events' (hv-spec's `abi::held`), names a register of child `p`'s VPs
/// in `s` only if the child is a stage A one (`spec::named`).
pub(super) proof fn lemma_held_named<V: Vps>(s: State, p: nat, n: nat)
    requires
        super::spec::named::<V>(s, p, n),
        held::names().contains(n),
        s.is_child(p),
    ensures
        !s.partitions[p].apic,
{
    V::lemma_known_only();
    held::proofs::lemma_apart();
}

/// Only the input pairs, not the dirty register page or the interrupt shadow, set the held events'
/// registers (hv-spec's `abi::held`), and a list that can't name them (`spec::lists`) writes none,
/// so that a VP's record keeps all that such a list writes but the TSC and the hypercall page's
/// registers (`spec::recorded`).
pub(super) proof fn lemma_held_written<V: Vps>(
    pairs: Seq<(u32, u128)>,
    dirty: Seq<(u32, u128)>,
    state: Option<u128>,
)
    requires
        settable::<V>(pairs, dirty),
    ensures
        ({
            let (w, pr) = (written(regs_of(dirty), state, regs_of(pairs)), regs_of(pairs));
            &&& forall|n: RegId| #[trigger]
                held::names().contains(n) ==> w.contains_key(n) == pr.contains_key(n) && (
                w.contains_key(n) ==> w[n] == pr[n])
            &&& lists::<V>(pairs, dirty) ==> recorded(w) == w.remove(TSC as nat).remove_keys(
                page_registers(),
            )
        }),
{
    let (a, b) = (reg(name::HELD_EVENTS0), reg(name::HELD_EVENTS1));
    let w = written(regs_of(dirty), state, regs_of(pairs));
    V::lemma_known_only();
    held::proofs::lemma_apart();
    assert(held::names().contains(a) && held::names().contains(b));
    assert(hv_spec::abi::decode::vp::known_register(INTERRUPT_STATE as nat));
    lemma_regs_of_absent(dirty, a);
    lemma_regs_of_absent(dirty, b);
    if lists::<V>(pairs, dirty) {
        lemma_regs_of_absent(pairs, a);
        lemma_regs_of_absent(pairs, b);
        assert(recorded(w) =~= w.remove(TSC as nat).remove_keys(page_registers()));
    }
}

/// A VP that may hold registers `regs` may hold the held events' among them, by hv-spec's rule for
/// their values (`abi::held::valid`).
pub(super) proof fn lemma_held_values<V: Vps>(vp: Vp, regs: Regs)
    requires
        valid_all::<V>(vp.cpuid, regs),
    ensures
        forall|n: RegId| #[trigger]
            held::names().contains(n) && regs.contains_key(n) ==> held::valid(n, regs[n]),
{
    V::lemma_abi();
    assert forall|n: RegId| #[trigger]
        held::names().contains(n) && regs.contains_key(n) implies held::valid(n, regs[n]) by {
        assert(V::value_valid(vp.cpuid, n, regs[n]) == value_valid(vp, n, regs[n]));
        hv_spec::abi::registers::proofs::lemma_held_valid(vp.cpuid, n, regs[n]);
    }
}

/// Only the input pairs, not the dirty register page or the interrupt shadow, can change the
/// partition's TSC offset or hypercall page registers.
pub(super) proof fn lemma_partition_registers_written<V: Vps>(
    pairs: Seq<(u32, u128)>,
    dirty: Seq<(u32, u128)>,
    state: Option<u128>,
)
    requires
        settable::<V>(pairs, dirty),
    ensures
        ({
            let (w, pr) = (written(regs_of(dirty), state, regs_of(pairs)), regs_of(pairs));
            &&& w.contains_key(TSC as nat) == pr.contains_key(TSC as nat)
            &&& w.contains_key(HYPERCALL as nat) == pr.contains_key(HYPERCALL as nat)
            &&& w.contains_key(GUEST_OS_ID as nat) == pr.contains_key(GUEST_OS_ID as nat)
            &&& pr.contains_key(HYPERCALL as nat) ==> w[HYPERCALL as nat] == pr[HYPERCALL as nat]
            &&& pr.contains_key(GUEST_OS_ID as nat) ==> w[GUEST_OS_ID as nat]
                == pr[GUEST_OS_ID as nat]
            &&& w.contains_key(REFERENCE_TSC as nat) == pr.contains_key(REFERENCE_TSC as nat)
            &&& pr.contains_key(REFERENCE_TSC as nat) ==> w[REFERENCE_TSC as nat]
                == pr[REFERENCE_TSC as nat]
        }),
{
    V::lemma_known_pages();
    assert(page_registers().contains(HYPERCALL as nat));
    assert(page_registers().contains(GUEST_OS_ID as nat));
    assert(page_registers().contains(REFERENCE_TSC as nat));
    lemma_regs_of_absent(dirty, TSC as nat);
    lemma_regs_of_absent(dirty, HYPERCALL as nat);
    lemma_regs_of_absent(dirty, GUEST_OS_ID as nat);
    lemma_regs_of_absent(dirty, REFERENCE_TSC as nat);
}

/// SetVpRegisters' lists (`spec::settable`): the input's `pairs`, as the call takes them, and the
/// register page's dirty fields `changed`, which name distinct registers of the page's
/// (`spec::dirty_list`), which v0 knows.
pub(super) proof fn lemma_dirty_lists<V: Vps>(pairs: Seq<(u32, u128)>, changed: Seq<(u32, u128)>)
    requires
        settable::<V>(pairs, Seq::empty()),
        dirty_list(changed),
        forall|n: nat| dirty_name(n) ==> #[trigger] V::known(n),
    ensures
        settable::<V>(pairs, changed),
        lists::<V>(Seq::empty(), changed),
{
    assert forall|k: int| #![trigger changed[k]] 0 <= k < changed.len() implies V::known(
        changed[k].0 as nat,
    ) && changed[k].0 != TSC && changed[k].0 != INTERRUPT_STATE && changed[k].0
        != name::PENDING_INTERRUPTION.0 by {
        assert(dirty_name(changed[k].0 as nat));
    }
}

/// The pages' targets that the input `pairs` place where child `part` maps them
/// (`targets_mapped`) are placed so by the registers that SetVpRegisters writes too, the dirty
/// register page's fields `dirty` and the interrupt state `state` below the pairs: only the pairs
/// set the hypercall MSR and the reference TSC MSR (`lemma_partition_registers_written`).
pub(super) proof fn lemma_targets_written<V: Vps>(
    part: Partition,
    pairs: Seq<(u32, u128)>,
    dirty: Seq<(u32, u128)>,
    state: Option<u128>,
    target: Result<Option<u64>, ()>,
    tsc_target: Result<Option<u64>, ()>,
)
    requires
        settable::<V>(pairs, dirty),
        targets_mapped(part, regs_of(pairs), target, tsc_target),
    ensures
        targets_mapped(part, written(regs_of(dirty), state, regs_of(pairs)), target, tsc_target),
{
    reveal(targets_mapped);
    lemma_partition_registers_written::<V>(pairs, dirty, state);
}

/// Whether VP `v`'s partition takes the synthetic MSRs' registers of `regs` (hv-spec's
/// `page_regs_valid`) doesn't depend on the partition's VPs: a hold that finds the VP as `vp`
/// keeps it.
pub(super) proof fn lemma_page_regs_valid(pre: State, v: VpRef, vp: Vp, regs: Regs)
    ensures
        page_regs_valid(pre.with_vp(v, vp).partitions[v.partition], regs) == ({
            let part = pre.partitions[v.partition];
            &&& regs.contains_key(HYPERCALL as nat) ==> page_mapped(
                part,
                regs[HYPERCALL as nat] as nat,
            )
            &&& regs.contains_key(REFERENCE_TSC as nat) ==> tsc_page_mapped(
                part,
                regs[REFERENCE_TSC as nat] as nat,
            )
        }),
{
}

/// A table whose VP directory changed nothing that hv-spec sees, such as when a CreateVp that found
/// no pool frame gave back the frames that it took, refines the same state.
pub(super) proof fn lemma_kept<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    s: State,
)
    requires
        before.refines(s),
        after == (Partitions { frames: after.frames, vps: after.vps, ..before }),
        after.frames.wf(),
        after.frames@ == before.frames@,
        after.vps.wf(),
        after.vps.cpus() == before.vps.cpus(),
        after.vps.enterable() == before.vps.enterable(),
        after.vps.held() == before.vps.held(),
        forall|q: nat| #[trigger] after.vps.tsc_offset(q) == before.vps.tsc_offset(q),
        forall|q: nat| #[trigger] after.vps.msrs(q) == before.vps.msrs(q),
        forall|q: nat| #[trigger] after.vps.hypercall_page(q) == before.vps.hypercall_page(q),
        forall|q: nat| #[trigger] after.vps.phase(q) == before.vps.phase(q),
        forall|q: nat| #[trigger] after.vps.vps(q) == before.vps.vps(q),
        forall|q: nat| #[trigger] after.vps.metadata(q) == before.vps.metadata(q),
    ensures
        after.refines(s),
        crate::partition::o1::call::kept(after, before),
{
    crate::partition::o1::call::lemma_kept_root(before, after);
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
    }
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        assert(before.vps.phase(q) == before.phase(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies s.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.live(q));
    }
    crate::partition::coverage::lemma_covers_kept(before, after);
    crate::partition::pool_side::lemma_hidden_kept(before, after);
    crate::partition::o1::table::lemma_discs_kept(before, after);
    crate::partition::o1::release::lemma_unreached_kept(before, after);
    crate::partition::o1::drops::lemma_drops_kept(before, after);
}

/// A call that refreshed VP `v` of a child takes effect where the VP ran meanwhile: from the view
/// `pre`, only the VP's registers, activity, and pending events changed, which other CPUs'
/// dispatches may do while the call runs on CPU `me`. A VP of a child in setup doesn't run, so
/// its call doesn't refresh it, and a VP that a triple fault shut down doesn't run either, so its
/// refresh only adds pending events, from the sources that the view holds (`from_child`), none of
/// them the PIC, or, once a stage B VP's read of its APIC side refreshed it, changes only what
/// `shut_run` lets IPIs change there: its vLAPIC's registers, and its pending events, which keep all
/// but a latched SIPI and gain none of the PIC's.
pub(super) proof fn lemma_settles(pre: State, lin: State, v: VpRef, me: CpuId)
    requires
        inv(pre),
        inv(lin),
        refreshed(pre, lin, v),
        v.partition != ROOT,
        pre.vp(v).run is Idle,
        pre.partitions[v.partition].phase is Setup ==> lin.vp(v) == pre.vp(v),
        pre.vp(v).activity is Shutdown ==> {
            ||| {
                &&& lin.vp(v) == (Vp { events: lin.vp(v).events, ..pre.vp(v) })
                &&& pre.vp(v).events.subset_of(lin.vp(v).events)
                &&& lin.vp(v).events == pre.vp(v).events || forall|e: Event| #[trigger]
                    lin.vp(v).events.contains(e) ==> from_child(e, v.partition)
            }
            ||| shut_run(pre.partitions[v.partition].apic, pre.vp(v), lin.vp(v))
        },
    ensures
        runs_settle(pre, lin, me),
{
    assert(lin.partitions.dom() =~= pre.partitions.dom());
    assert forall|p: PartitionId|
        #![trigger lin.partitions[p]]
        lin.partitions.contains_key(p) implies vps_run(pre.partitions[p], lin.partitions[p]) by {
        let (a, b) = (pre.partitions[p], lin.partitions[p]);
        assert(b.vps.dom() =~= a.vps.dom());
        assert forall|i: VpIndex| #![trigger b.vps[i]] b.vps.contains_key(i) implies b.vps[i]
            == Vp {
            run: b.vps[i].run,
            regs: b.vps[i].regs,
            activity: b.vps[i].activity,
            events: b.vps[i].events,
            ..a.vps[i]
        } by {}
        if a.phase is Setup {
            assert(b.vps =~= a.vps);
        }
        assert forall|i: VpIndex|
            #![trigger b.vps[i]]
            b.vps.contains_key(i) && a.vps[i].run is Idle
                && a.vps[i].activity is Shutdown implies shut_run(a.apic, a.vps[i], b.vps[i]) by {
            reveal(from_child);
            if p != v.partition || i != v.index {
                assert(b.vps[i] == a.vps[i]);
            }
        }
    }
    // The VP that `me` runs isn't `v`, which is idle.
    if pre.cpus.contains_key(me) && pre.cpus[me].mode is Child {
        assert(pre.vp(pre.running(me)).run == (RunState::Running { cpu: me }));
    }
}

/// An addressed APIC hold may refresh the receiver even when it did not pend the fixed vector.
pub(super) proof fn lemma_addressed_settles(s: State, v: VpRef, x: Vp, me: CpuId)
    requires
        inv(s),
        s.is_child(v.partition),
        s.has_vp(v),
        s.vp(v).run is Idle,
        s.partitions[v.partition].apic,
        s.partitions[v.partition].phase is Finalized,
        x == (Vp { regs: x.regs, events: x.events, ..s.vp(v) }),
        forall|e: Event| #[trigger] x.events.contains(e) ==> from_child(e, v.partition),
        s.vp(v).activity is Shutdown ==> shut_run(true, s.vp(v), x),
    ensures
        super::spec::addressed_at(s, s.with_vp(v, x), v),
        runs_settle(s, s.with_vp(v, x), me),
{
    assert forall|e: Event| #[trigger] x.events.contains(e) implies s.permitted_source(v, e.source)
        && !(e.source is Pic) by {
        reveal(from_child);
    }
    lemma_vp_update(s, v, x);
    lemma_settles(s, s.with_vp(v, x), v, me);
}

/// A stage B VP that a triple fault shut down, `x` in the view, changes only as `vps_run` lets
/// other CPUs' runs change it (`shut_run`) once its hold, which found it as `m`, and a read of its
/// APIC side, which refreshed it to `y`, took it: the hold kept its view but for its pending
/// events, which only grew, and the read changed only its vLAPIC's registers and its pending
/// events, which kept all but a latched SIPI, and which come from the sources that the view of a VP
/// of child `p` holds (`from_child`), none of them the PIC.
pub(super) proof fn lemma_shut_read(x: Vp, m: Vp, y: Vp, p: nat)
    requires
        x.activity is Shutdown ==> m == (Vp { events: m.events, ..x }),
        x.activity is Shutdown ==> x.events.subset_of(m.events),
        y == (Vp { regs: y.regs, activity: y.activity, events: y.events, ..m }),
        (y.activity is Shutdown) == (m.activity is Shutdown),
        m.activity is Shutdown ==> y.regs.remove_keys(vlapic_names()) == m.regs.remove_keys(
            vlapic_names(),
        ),
        m.activity is Shutdown ==> forall|e: Event| #[trigger]
            m.events.contains(e) && !is_sipi(e) ==> y.events.contains(e),
        forall|e: Event| #[trigger] y.events.contains(e) ==> from_child(e, p),
    ensures
        x.activity is Shutdown ==> shut_run(true, x, y),
{
    reveal(from_child);
    if x.activity is Shutdown {
        assert forall|e: Event| #[trigger]
            x.events.contains(e) && !is_sipi(e) implies y.events.contains(e) by {
            assert(m.events.contains(e));
        }
    }
}

/// A call that found VP `v` of a finalized child running on CPU `c`, which isn't `me`, the
/// caller's, fails where that CPU's dispatch ran the VP: `pre` with `v` running on `c`. No child
/// VP runs in the lock holder's view, so `c` is a root CPU there, as a dispatch needs. The lock
/// holder doesn't see the length of the VMCALL that dispatched `v`, and `hold_failed` doesn't
/// depend on it, so the state takes 0. A VP that a triple fault shut down doesn't run, so `v` isn't
/// one. Only `v` changed, and it runs on `c`, so the view lags behind that state there alone
/// (`runs_lag`).
pub(super) proof fn lemma_hold_failed<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    s: State,
    v: VpRef,
    c: CpuId,
    me: CpuId,
)
    requires
        t.refines(s),
        inv(s),
        s.is_child(v.partition),
        s.has_vp(v),
        s.partitions[v.partition].phase is Finalized,
        c < t.vps.cpus(),
        c != me,
        !(t.vps.vps(v.partition)[v.index].activity is Shutdown),
    ensures
        hold_failed(s, dispatch(s, c, v, 0), v, me),
{
    let lin = dispatch(s, c, v, 0);
    assert(s.cpus.contains_key(c));
    if s.cpus[c].mode is Child {
        let w = s.cpus[c].mode->vp;
        assert(s.partitions[w.partition] == t.child_view(w.partition));
        assert(t.vps.vps(w.partition).contains_key(w.index));
    }
    assert(s.partitions[v.partition] == t.child_view(v.partition));
    assert(t.vps.vps(v.partition).contains_key(v.index));
    lemma_dispatch(s, c, v, 0);
    assert(lin.partitions.dom() =~= s.partitions.dom());
    assert(lin.cpus.dom() =~= s.cpus.dom());
    assert forall|p: PartitionId|
        #![trigger lin.partitions[p]]
        lin.partitions.contains_key(p) implies vps_run(s.partitions[p], lin.partitions[p]) by {
        let (a, b) = (s.partitions[p], lin.partitions[p]);
        assert(b.vps.dom() =~= a.vps.dom());
        assert forall|i: VpIndex| #![trigger b.vps[i]] b.vps.contains_key(i) implies b.vps[i]
            == Vp {
            run: b.vps[i].run,
            regs: b.vps[i].regs,
            activity: b.vps[i].activity,
            events: b.vps[i].events,
            ..a.vps[i]
        } by {}
        assert forall|i: VpIndex|
            #![trigger b.vps[i]]
            b.vps.contains_key(i) && a.vps[i].run is Idle
                && a.vps[i].activity is Shutdown implies shut_run(a.apic, a.vps[i], b.vps[i]) by {
            if p != v.partition || i != v.index {
                assert(b.vps[i] == a.vps[i]);
            }
        }
    }
    // The VP that `me` runs isn't `v`, which is idle.
    if s.cpus.contains_key(me) && s.cpus[me].mode is Child {
        assert(s.vp(s.running(me)).run == (RunState::Running { cpu: me }));
    }
    assert(runs_settle(s, lin, me));
    assert(runs_lag(s, lin, me)) by {
        reveal(env::runs_lag);
        assert forall|p: PartitionId, i: VpIndex|
            #![trigger lin.partitions[p].vps[i]]
            lin.partitions.contains_key(p) && lin.partitions[p].vps.contains_key(i)
                && lin.partitions[p].vps[i] != s.partitions[p].vps[i] implies {
            let run = lin.partitions[p].vps[i].run;
            run is Running && run->cpu != me
        } by {
            if p != v.partition || i != v.index {
                assert(lin.partitions[p].vps[i] == s.partitions[p].vps[i]);
            }
        }
    }
}

/// A new VP of child `v.partition`, with run page `pages`, whose records took free pool frames,
/// makes the table refine the state after CreateVp, once those frames are counted.
pub(super) proof fn lemma_created<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    v: VpRef,
    pages: Set<Frame>,
)
    requires
        before.refines(pre),
        inv(pre),
        abi_properties(),
        before.live(v.partition),
        v.index < MAX_VPS,
        after == (Partitions { frames: after.frames, vps: after.vps, ..before }),
        after.frames.wf(),
        after.vps.wf(),
        after.vps.cpus() == before.vps.cpus(),
        after.vps.enterable() == before.vps.enterable(),
        after.vps.held() == before.vps.held(),
        forall|q: nat| #[trigger] after.vps.tsc_offset(q) == before.vps.tsc_offset(q),
        forall|q: nat| #[trigger] after.vps.msrs(q) == before.vps.msrs(q),
        forall|q: nat| #[trigger] after.vps.hypercall_page(q) == before.vps.hypercall_page(q),
        forall|q: nat| #[trigger] after.vps.phase(q) == before.vps.phase(q),
        forall|q: nat| q != v.partition ==> #[trigger] after.vps.vps(q) == before.vps.vps(q),
        forall|q: nat|
            q != v.partition ==> #[trigger] after.vps.metadata(q) == before.vps.metadata(q),
        after.vps.vps(v.partition) == before.vps.vps(v.partition).insert(
            v.index,
            Vp {
                run: RunState::Idle,
                activity: Activity::Active,
                regs: if before.child(v.partition).apic {
                    hv_spec::abi::apic::defaults(
                        v.index,
                        rate(before.child(v.partition).apic_frequency as nat, before.tsc_hz as nat),
                    )
                } else {
                    Map::empty()
                },
                events: Set::empty(),
                cpuid: Map::empty(),
                run_page: pages,
                window: false,
            },
        ),
        before.vps.metadata(v.partition) <= after.vps.metadata(v.partition),
        retabled(
            before.frames@,
            after.frames@,
            v.partition,
            before.vps.metadata(v.partition),
            after.vps.metadata(v.partition),
        ),
    ensures
        pool_moves(create(pre, v, pages), State { frames: after.frames@, ..create(pre, v, pages) }),
        after.refines(State { frames: after.frames@, ..create(pre, v, pages) }),
        crate::partition::o1::call::kept(after, before),
{
    crate::partition::o1::call::lemma_kept_root(before, after);
    let p = v.partition;
    let created = create(pre, v, pages);
    let post = State { frames: after.frames@, ..created };
    let tables = before.child(p).space.tables();
    let from = before.vps.metadata(p);
    let to = after.vps.metadata(p);
    assert(pool_of(before.frames@, p) == tables + from);
    assert(pre.partitions[p] == before.child_view(p));
    assert(timer_rate(pre.partitions[p].props, pre.platform.tsc_frequency) == rate(
        before.child(p).apic_frequency as nat,
        before.tsc_hz as nat,
    )) by {
        reveal(timer_rate);
    }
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
    assert(after.vps.vps(p).contains_key(v.index));
    // The new VP is a stage B one exactly if its child is: CreateVp gives it IA32_APIC_BASE and
    // `InitialApicId` then (hv-spec's `abi::apic::defaults`).
    assert forall|q: PartitionId, i: nat|
        #![trigger after.vps.vps(q)[i]]
        after.vps.vps(q).contains_key(i) implies after.vps.vps(q)[i].run is Idle && i < MAX_VPS
        && stage_b(after.vps.vps(q)[i]) == after.child(q).apic by {
        if q != p || i != v.index {
            assert(before.vps.vps(q)[i] == after.vps.vps(q)[i]);
        }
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
    assert(post.frames.dom() =~= created.frames.dom());
    assert forall|f: Frame| #[trigger]
        post.frames.contains_key(f) && post.frames[f] != created.frames[f] implies {
        &&& created.frames[f] is HvPool
        &&& post.frames[f] is HvPool
        &&& created.frames[f]->user is Some ==> created.partitions.contains_key(
            created.frames[f]->user->0,
        )
        &&& post.frames[f]->user is Some ==> created.partitions.contains_key(
            post.frames[f]->user->0,
        )
    } by {
        assert(after.frames@[f] != before.frames@[f]);
    }
    crate::partition::coverage::lemma_covers_kept(before, after);
    crate::partition::pool_side::lemma_taken(before, after, pre);
    crate::partition::o1::table::lemma_discs_kept(before, after);
    crate::partition::o1::release::lemma_unreached_kept(before, after);
    crate::partition::o1::drops::lemma_drops_kept(before, after);
}

/// Deleting VP `v`, which the lock holder's view shows idle, once its records returned to the free
/// pool, makes the table refine the state after DeleteVp.
pub(super) proof fn lemma_deleted<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    v: VpRef,
)
    requires
        before.refines(pre),
        before.live(v.partition),
        before.vps.vps(v.partition).contains_key(v.index),
        after == (Partitions { frames: after.frames, vps: after.vps, ..before }),
        after.frames.wf(),
        after.vps.wf(),
        after.vps.cpus() == before.vps.cpus(),
        after.vps.enterable() == before.vps.enterable(),
        after.vps.held() == before.vps.held(),
        forall|q: nat| #[trigger] after.vps.tsc_offset(q) == before.vps.tsc_offset(q),
        forall|q: nat| #[trigger] after.vps.msrs(q) == before.vps.msrs(q),
        forall|q: nat| #[trigger] after.vps.hypercall_page(q) == before.vps.hypercall_page(q),
        forall|q: nat| #[trigger] after.vps.phase(q) == before.vps.phase(q),
        forall|q: nat| q != v.partition ==> #[trigger] after.vps.vps(q) == before.vps.vps(q),
        forall|q: nat|
            q != v.partition ==> #[trigger] after.vps.metadata(q) == before.vps.metadata(q),
        after.vps.vps(v.partition) == before.vps.vps(v.partition).remove(v.index),
        after.vps.metadata(v.partition) <= before.vps.metadata(v.partition),
        after.vps.vps(v.partition).is_empty() ==> after.vps.metadata(v.partition).is_empty(),
        retabled(
            before.frames@,
            after.frames@,
            v.partition,
            before.vps.metadata(v.partition),
            after.vps.metadata(v.partition),
        ),
    ensures
        valid(pre, Call::DeleteVp { vp: v }),
        pool_moves(delete(pre, v), State { frames: after.frames@, ..delete(pre, v) }),
        after.refines(State { frames: after.frames@, ..delete(pre, v) }),
        crate::partition::o1::call::kept(after, before),
{
    crate::partition::o1::call::lemma_kept_root(before, after);
    let p = v.partition;
    let deleted = delete(pre, v);
    let post = State { frames: after.frames@, ..deleted };
    let tables = before.child(p).space.tables();
    let from = before.vps.metadata(p);
    let to = after.vps.metadata(p);
    assert(pool_of(before.frames@, p) == tables + from);
    assert(pre.partitions[p] == before.child_view(p));
    assert(pre.vp(v).run is Idle);
    lemma_retabled_hides(before, after, p, from, to);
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
            if pool_of(after.frames@, q).contains(f) && !(from.contains(f) && !to.contains(f)) {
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
    assert forall|q: PartitionId, i: nat|
        #![trigger after.vps.vps(q)[i]]
        after.vps.vps(q).contains_key(i) implies after.vps.vps(q)[i].run is Idle && i < MAX_VPS by {
        assert(before.vps.vps(q)[i] == after.vps.vps(q)[i]);
    }
    assert(pre.routes =~= Set::empty());
    assert(deleted.routes =~= Set::empty());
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
    assert(post.frames.dom() =~= deleted.frames.dom());
    assert forall|f: Frame| #[trigger]
        post.frames.contains_key(f) && post.frames[f] != deleted.frames[f] implies {
        &&& deleted.frames[f] is HvPool
        &&& post.frames[f] is HvPool
        &&& deleted.frames[f]->user is Some ==> deleted.partitions.contains_key(
            deleted.frames[f]->user->0,
        )
        &&& post.frames[f]->user is Some ==> deleted.partitions.contains_key(
            post.frames[f]->user->0,
        )
    } by {
        assert(after.frames@[f] != before.frames@[f]);
        assert(pool_of(before.frames@, p).contains(f));
    }
    crate::partition::coverage::lemma_covers_kept(before, after);
    crate::partition::pool_side::lemma_hidden_kept(before, after);
    crate::partition::o1::table::lemma_discs_kept(before, after);
    crate::partition::o1::release::lemma_unreached_kept(before, after);
    crate::partition::o1::drops::lemma_drops_kept(before, after);
}

/// `names_of` holds each name in the list.
pub(super) proof fn lemma_names_of(names: Seq<u32>, k: int)
    requires
        0 <= k < names.len(),
    ensures
        names_of(names).contains(names[k] as nat),
    decreases names.len(),
{
    if k < names.len() - 1 {
        assert(names.drop_last()[k] == names[k]);
        lemma_names_of(names.drop_last(), k);
    }
}

/// `regs_of` gives no register that no pair names.
pub(super) proof fn lemma_regs_of_absent(pairs: Seq<(u32, u128)>, n: RegId)
    requires
        forall|j: int| #![trigger pairs[j]] 0 <= j < pairs.len() ==> pairs[j].0 as nat != n,
    ensures
        !regs_of(pairs).contains_key(n),
    decreases pairs.len(),
{
    if pairs.len() > 0 {
        let rest = pairs.drop_last();
        assert forall|j: int| #![trigger rest[j]] 0 <= j < rest.len() implies rest[j].0 as nat
            != n by {
            assert(rest[j] == pairs[j]);
        }
        lemma_regs_of_absent(rest, n);
        assert(pairs.last() == pairs[pairs.len() - 1]);
    }
}

/// The register page's dirty fields, the first `n` of `fields`, give neither IA32_APIC_BASE nor
/// `InitialApicId`, which no field of the page holds.
pub(super) proof fn lemma_dirty_unmarked(fields: Seq<(u32, u128)>, n: int)
    requires
        0 <= n <= fields.len(),
        forall|k: int| 0 <= k < n ==> dirty_name(#[trigger] fields[k].0 as nat),
    ensures
        !regs_of(fields.take(n)).contains_key(reg(name::APIC_BASE)),
        !regs_of(fields.take(n)).contains_key(reg(name::INITIAL_APIC_ID)),
{
    let pairs = fields.take(n);
    assert forall|j: int| #![trigger pairs[j]] 0 <= j < pairs.len() implies pairs[j].0 as nat
        != reg(name::APIC_BASE) && pairs[j].0 as nat != reg(name::INITIAL_APIC_ID) by {
        assert(dirty_name(fields[j].0 as nat));
    }
    lemma_regs_of_absent(pairs, reg(name::APIC_BASE));
    lemma_regs_of_absent(pairs, reg(name::INITIAL_APIC_ID));
}

/// The registers that SetVpRegisters writes to VP `v` in `s` (`set_registers`), from the input's
/// pairs and the register page's dirty fields that `settable` names, are v0's, the hypercall
/// page's, or the held events', so neither IA32_APIC_BASE nor `InitialApicId`, which mark a stage B
/// VP (`ports::spec::stage_b`).
pub(super) proof fn lemma_written_unmarked<V: Vps>(
    s: State,
    v: VpRef,
    pairs: Seq<(u32, u128)>,
    dirty: Seq<(u32, u128)>,
)
    requires
        settable::<V>(pairs, dirty),
    ensures
        !set_registers::<V>(s, v, regs_of(pairs), regs_of(dirty))->regs.contains_key(
            reg(name::APIC_BASE),
        ),
        !set_registers::<V>(s, v, regs_of(pairs), regs_of(dirty))->regs.contains_key(
            reg(name::INITIAL_APIC_ID),
        ),
{
    V::lemma_known_only();
    assert(!held::names().contains(reg(name::APIC_BASE)));
    assert(!held::names().contains(reg(name::INITIAL_APIC_ID)));
    assert(!hv_spec::abi::decode::vp::known_register(reg(name::APIC_BASE)));
    assert(!hv_spec::abi::decode::vp::known_register(reg(name::INITIAL_APIC_ID)));
    assert(!page_registers().contains(reg(name::APIC_BASE)));
    assert(!page_registers().contains(reg(name::INITIAL_APIC_ID)));
    lemma_regs_of_absent(pairs, reg(name::APIC_BASE));
    lemma_regs_of_absent(pairs, reg(name::INITIAL_APIC_ID));
    lemma_regs_of_absent(dirty, reg(name::APIC_BASE));
    lemma_regs_of_absent(dirty, reg(name::INITIAL_APIC_ID));
}

/// A write of registers `regs`, none of which marks a stage B VP, keeps VP `vp`'s stage
/// (`ports::spec::stage_b`).
pub(super) proof fn lemma_unmarked(vp: Vp, regs: Regs)
    requires
        !regs.contains_key(reg(name::APIC_BASE)),
        !regs.contains_key(reg(name::INITIAL_APIC_ID)),
    ensures
        stage_b(Vp { regs: vp.regs.union_prefer_right(regs), ..vp }) == stage_b(vp),
{
}

/// `regs_of` gives register `n` the value of the last pair that names it, pair `k`.
pub(super) proof fn lemma_regs_of_last(pairs: Seq<(u32, u128)>, k: int, n: RegId)
    requires
        0 <= k < pairs.len(),
        pairs[k].0 as nat == n,
        forall|j: int| #![trigger pairs[j]] k < j < pairs.len() ==> pairs[j].0 as nat != n,
    ensures
        regs_of(pairs).contains_key(n),
        regs_of(pairs)[n] == pairs[k].1 as int,
    decreases pairs.len(),
{
    let rest = pairs.drop_last();
    assert(pairs.last() == pairs[pairs.len() - 1]);
    if k < pairs.len() - 1 {
        assert(rest[k] == pairs[k]);
        assert forall|j: int| #![trigger rest[j]] k < j < rest.len() implies rest[j].0 as nat
            != n by {
            assert(rest[j] == pairs[j]);
        }
        lemma_regs_of_last(rest, k, n);
    }
}

/// A register that `regs_of` gives has a last pair that names it, `k`, which gives its value.
pub(super) proof fn lemma_regs_of_present(pairs: Seq<(u32, u128)>, n: RegId) -> (k: int)
    requires
        regs_of(pairs).contains_key(n),
    ensures
        0 <= k < pairs.len(),
        pairs[k].0 as nat == n,
        last(pairs, k),
        regs_of(pairs)[n] == pairs[k].1 as int,
    decreases pairs.len(),
{
    let rest = pairs.drop_last();
    assert(pairs.last() == pairs[pairs.len() - 1]);
    if pairs.last().0 as nat == n {
        (pairs.len() - 1) as int
    } else {
        let k = lemma_regs_of_present(rest, n);
        assert(rest[k] == pairs[k]);
        assert forall|j: int| #![trigger pairs[j]] k < j < pairs.len() implies pairs[j].0
            != pairs[k].0 by {
            if j < pairs.len() - 1 {
                assert(rest[j] == pairs[j]);
            }
        }
        k
    }
}

/// `regs_of` gives every register that a pair names.
pub(super) proof fn lemma_regs_of_named(pairs: Seq<(u32, u128)>, k: int)
    requires
        0 <= k < pairs.len(),
    ensures
        regs_of(pairs).contains_key(pairs[k].0 as nat),
    decreases pairs.len(),
{
    let rest = pairs.drop_last();
    if k < pairs.len() - 1 {
        assert(rest[k] == pairs[k]);
        lemma_regs_of_named(rest, k);
    }
}

/// `regs_of` of a list with pair `x` first: `x`'s register, below the others.
pub(super) proof fn lemma_regs_of_first(x: (u32, u128), rest: Seq<(u32, u128)>)
    ensures
        regs_of(seq![x] + rest) == Map::<RegId, int>::empty().insert(
            x.0 as nat,
            x.1 as int,
        ).union_prefer_right(regs_of(rest)),
    decreases rest.len(),
{
    let first = Map::<RegId, int>::empty().insert(x.0 as nat, x.1 as int);
    if rest.len() == 0 {
        let s = seq![x] + rest;
        assert(s =~= seq![x]);
        assert(s.drop_last() =~= Seq::<(u32, u128)>::empty());
        assert(s.last() == x);
        assert(regs_of(s.drop_last()) == Map::<RegId, int>::empty());
        assert(regs_of(rest) == Map::<RegId, int>::empty());
        assert(regs_of(s) =~= first.union_prefer_right(regs_of(rest)));
    } else {
        let s = seq![x] + rest;
        assert(s.drop_last() =~= seq![x] + rest.drop_last());
        assert(s.last() == rest.last());
        lemma_regs_of_first(x, rest.drop_last());
        assert(regs_of(s) =~= first.union_prefer_right(regs_of(rest)));
    }
}

/// `regs_of` of the pairs from `k` on: pair `k`'s register, below the later pairs'.
pub(super) proof fn lemma_regs_of_skip(pairs: Seq<(u32, u128)>, k: int)
    requires
        0 <= k < pairs.len(),
    ensures
        regs_of(pairs.skip(k)) == Map::<RegId, int>::empty().insert(
            pairs[k].0 as nat,
            pairs[k].1 as int,
        ).union_prefer_right(regs_of(pairs.skip(k + 1))),
{
    assert(pairs.skip(k) =~= seq![pairs[k]] + pairs.skip(k + 1));
    lemma_regs_of_first(pairs[k], pairs.skip(k + 1));
}

/// `regs_of` of the first `k + 1` pairs: the first `k` pairs', with pair `k`'s over them.
pub(super) proof fn lemma_regs_of_take(pairs: Seq<(u32, u128)>, k: int)
    requires
        0 <= k < pairs.len(),
    ensures
        regs_of(pairs.take(k + 1)) == regs_of(pairs.take(k)).insert(
            pairs[k].0 as nat,
            pairs[k].1 as int,
        ),
{
    assert(pairs.take(k + 1).drop_last() =~= pairs.take(k));
    assert(pairs.take(k + 1).last() == pairs[k]);
}

/// A state is itself with any of its VPs refreshed to what it was.
pub(super) proof fn lemma_unrefreshed(s: State, v: VpRef)
    requires
        s.has_vp(v),
    ensures
        s.with_vp(v, s.vp(v)) == s,
        refreshed(s, s, v),
{
    let part = s.partitions[v.partition];
    let vp = s.vp(v);
    assert(Vp { regs: vp.regs, activity: vp.activity, events: vp.events, ..vp } == vp);
    assert(part.vps.insert(v.index, vp) =~= part.vps);
    assert(Partition { vps: part.vps.insert(v.index, vp), ..part } == part);
    assert(s.partitions.insert(v.partition, part) =~= s.partitions);
}

/// A table whose VP directory refreshed VP `v` from its record, once the lock holder held it,
/// refines `pre` with the VP refreshed, which meets the invariant: only the VP's registers,
/// activity, and pending events changed, and the events come from the sources that hv-spec permits
/// at the VP (`from_child`).
pub(super) proof fn lemma_refreshed<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    v: VpRef,
)
    requires
        before.refines(pre),
        inv(pre),
        before.live(v.partition),
        before.vps.vps(v.partition).contains_key(v.index),
        after == (Partitions { vps: after.vps, ..before }),
        after.vps.wf(),
        after.vps.cpus() == before.vps.cpus(),
        after.vps.enterable() == before.vps.enterable(),
        after.vps.held() == before.vps.held(),
        forall|q: nat| #[trigger] after.vps.tsc_offset(q) == before.vps.tsc_offset(q),
        forall|q: nat| #[trigger] after.vps.msrs(q) == before.vps.msrs(q),
        forall|q: nat| #[trigger] after.vps.hypercall_page(q) == before.vps.hypercall_page(q),
        forall|q: nat| #[trigger] after.vps.phase(q) == before.vps.phase(q),
        forall|q: nat| q != v.partition ==> #[trigger] after.vps.vps(q) == before.vps.vps(q),
        forall|q: nat| #[trigger] after.vps.metadata(q) == before.vps.metadata(q),
        ({
            let (b, a) = (before.vps.vps(v.partition), after.vps.vps(v.partition));
            let vp = a[v.index];
            &&& a == b.insert(v.index, vp)
            &&& vp == (Vp { regs: vp.regs, activity: vp.activity, events: vp.events, ..b[v.index] })
            &&& stage_b(vp) == stage_b(b[v.index])
            &&& forall|e: Event| #[trigger] vp.events.contains(e) ==> from_child(e, v.partition)
        }),
    ensures
        ({
            let lin = pre.with_vp(v, after.vps.vps(v.partition)[v.index]);
            &&& refreshed(pre, lin, v)
            &&& inv(lin)
            &&& after.refines(lin)
        }),
        crate::partition::o1::call::kept(after, before),
{
    crate::partition::o1::call::lemma_kept_root(before, after);
    let p = v.partition;
    let vp = after.vps.vps(p)[v.index];
    let lin = pre.with_vp(v, vp);
    assert(pre.partitions[p] == before.child_view(p));
    assert(pre.vp(v) == before.vps.vps(p)[v.index]);
    assert forall|e: Event| #[trigger] vp.events.contains(e) implies pre.permitted_source(
        v,
        e.source,
    ) && !(e.source is Pic) by {
        reveal(from_child);
    }
    lemma_vp_update(pre, v, vp);
    assert(lin.vp(v) == vp);
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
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
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId, i: nat|
        #![trigger after.vps.vps(q)[i]]
        after.vps.vps(q).contains_key(i) implies after.vps.vps(q)[i].run is Idle && i < MAX_VPS
        && stage_b(after.vps.vps(q)[i]) == after.child(q).apic by {
        if q != p || i != v.index {
            assert(before.vps.vps(q)[i] == after.vps.vps(q)[i]);
        }
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] lin.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies lin.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        if q == p {
            assert(lin.partitions[q].vps =~= after.vps.vps(q));
        }
    }
    crate::partition::coverage::lemma_covers_kept(before, after);
    crate::partition::pool_side::lemma_hidden_kept(before, after);
    crate::partition::o1::table::lemma_discs_kept(before, after);
    crate::partition::o1::release::lemma_unreached_kept(before, after);
    crate::partition::o1::drops::lemma_drops_kept(before, after);
}

/// Once the lock holder held VP `v`, `pre` with the VP refreshed from its record is where a call on
/// the VP takes effect, and it meets the invariant.
pub(super) proof fn lemma_held<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    mid: Partitions<A, S, E, I, V>,
    pre: State,
    v: VpRef,
)
    requires
        before.refines(pre),
        inv(pre),
        before.live(v.partition),
        before.vps.vps(v.partition).contains_key(v.index),
        ({
            let (b, a) = (before.vps.vps(v.partition), mid.vps.vps(v.partition));
            let vp = a[v.index];
            &&& a == b.insert(v.index, vp)
            &&& vp == (Vp { regs: vp.regs, activity: vp.activity, events: vp.events, ..b[v.index] })
            &&& forall|e: Event| #[trigger] vp.events.contains(e) ==> from_child(e, v.partition)
        }),
    ensures
        refreshed(pre, pre.with_vp(v, mid.vps.vps(v.partition)[v.index]), v),
        inv(pre.with_vp(v, mid.vps.vps(v.partition)[v.index])),
{
    let p = v.partition;
    let vp = mid.vps.vps(p)[v.index];
    assert(pre.partitions[p] == before.child_view(p));
    assert(pre.vp(v) == before.vps.vps(p)[v.index]);
    assert forall|e: Event| #[trigger] vp.events.contains(e) implies pre.permitted_source(
        v,
        e.source,
    ) && !(e.source is Pic) by {
        reveal(from_child);
    }
    lemma_vp_update(pre, v, vp);
    assert(pre.with_vp(v, vp).vp(v) == vp);
}

/// What a write's hold of VP `index` of child `p` hands over (`held_at`), as the write's checks
/// need it: the table `mid`, its VP directory, and the VP as the hold found it, and where the
/// write takes effect, `lin`.
pub(super) proof fn lemma_held_at<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    mid: Partitions<A, S, E, I, V>,
    pre: State,
    lin: State,
    p: nat,
    index: nat,
    held: bool,
)
    requires
        before.held_at(mid, pre, lin, p, index, held),
    ensures
        ({
            let v = VpRef { partition: p, index };
            let vp = mid.vps.vps(p)[index];
            &&& before.refines(pre)
            &&& p <= u16::MAX
            &&& mid.vps.wf()
            &&& mid.vps.vps(p).contains_key(index)
            &&& mid.vps.phase(p) == Some(hv_spec::state::Phase::Setup) || mid.vps.held() == Some(v)
            &&& mid.vps.held() is Some == held
            &&& lin == pre.with_vp(v, vp)
            &&& lin.vp(v) == vp
            &&& refreshed(pre, lin, v)
            &&& inv(lin)
            &&& lin.is_child(p)
            &&& vp.run is Idle
            &&& lin.partitions[p].apic == before.child(p).apic
            &&& (lin.partitions[p].phase is Finalized) == held
            &&& (pre.partitions[p].phase is Finalized) == held
            &&& stage_b(vp) == before.child(p).apic
        }),
{
    let v = VpRef { partition: p, index };
    lemma_register_slot(before, pre, v);
    assert(pre.partitions[p] == before.child_view(p));
    assert(stage_b(before.vps.vps(p)[index]) == before.child(p).apic) by {
        reveal(Partitions::wf);
    }
    assert(lin.vp(v) == mid.vps.vps(p)[index]);
}

/// A table whose VP directory gave VP `v` of a stage A child the registers `regs`, none of which
/// marks a stage B VP, over those of `vp`, where the call found it, but for the TSC, the hypercall
/// page's and the held events' (`spec::recorded`), the pending events that the last ones leave
/// (hv-spec's `abi::held::write`), and the activity `activity`, and whose child `v.partition` has
/// TSC offset `offset` if it's set, refines the state after SetVpState on `pre` with the VP as
/// found, with output offset `o`.
pub(super) proof fn lemma_written<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    v: VpRef,
    vp: Vp,
    regs: Regs,
    activity: Activity,
    offset: Option<u64>,
    o: int,
)
    requires
        before.refines(pre),
        before.live(v.partition),
        before.vps.vps(v.partition).contains_key(v.index),
        vp.run == before.vps.vps(v.partition)[v.index].run,
        tsc_register() == TSC as nat,
        tsc_offset_property() == TSC_OFFSET as nat,
        after == (Partitions { children: after.children, vps: after.vps, ..before }),
        after.children@ == before.children@.update(
            v.partition as int,
            after.children@[v.partition as int],
        ),
        after.live(v.partition),
        after.child(v.partition) == (Child {
            tsc_offset: if offset is Some {
                offset
            } else {
                before.child(v.partition).tsc_offset
            },
            ..before.child(v.partition)
        }),
        after.vps.wf(),
        after.vps.cpus() == before.vps.cpus(),
        after.vps.enterable() == before.vps.enterable(),
        after.vps.held() == before.vps.held(),
        forall|q: nat| #[trigger] after.vps.phase(q) == before.vps.phase(q),
        forall|q: nat| q != v.partition ==> #[trigger] after.vps.vps(q) == before.vps.vps(q),
        forall|q: nat| #[trigger] after.vps.metadata(q) == before.vps.metadata(q),
        forall|q: nat|
            q != v.partition ==> #[trigger] after.vps.tsc_offset(q) == before.vps.tsc_offset(q),
        forall|q: nat| #[trigger] after.vps.msrs(q) == before.vps.msrs(q),
        forall|q: nat|
            q != v.partition ==> #[trigger] after.vps.hypercall_page(q)
                == before.vps.hypercall_page(q),
        after.vps.hypercall_page(v.partition) == set_page(
            before.vps.hypercall_page(v.partition),
            regs,
        ),
        after.vps.tsc_offset(v.partition) == tsc_offset_of(after.child(v.partition).tsc_offset),
        after.vps.vps(v.partition) == before.vps.vps(v.partition).insert(
            v.index,
            Vp {
                regs: vp.regs.union_prefer_right(recorded(regs)),
                activity,
                events: held::write(vp.events, regs),
                ..vp
            },
        ),
        regs.contains_key(TSC as nat) == offset is Some,
        offset is Some ==> o == offset->0 as int,
        stage_b(vp) == stage_b(before.vps.vps(v.partition)[v.index]),
        !regs.contains_key(reg(name::APIC_BASE)),
        !regs.contains_key(reg(name::INITIAL_APIC_ID)),
        !before.child(v.partition).apic,
    ensures
        after.refines(set_state(pre.with_vp(v, vp), v, regs, activity, o)),
        crate::partition::o1::call::kept(after, before),
{
    assert forall|q: PartitionId| #[trigger] after.live(q) implies before.live(q) && after.child(
        q,
    ).space == before.child(q).space by {
        assert(after.children@[q as int] == before.children@[q as int] || q == v.partition);
    }
    crate::partition::o1::call::lemma_kept_root(before, after);
    let p = v.partition;
    let lin = pre.with_vp(v, vp);
    let x = Vp {
        regs: vp.regs.union_prefer_right(recorded(regs)),
        activity,
        events: held::write(vp.events, regs),
        ..vp
    };
    let post = set_state(lin, v, regs, activity, o);
    // The VP keeps its own registers, the page's go to the partition, and the held events' to the
    // VP's events.
    assert(own_regs(held::kept(regs)).remove(tsc_register()) =~= recorded(regs));
    let written = pre.with_vp(v, x);
    crate::partition::stats::proofs::lemma_counted_slot(before, p);
    crate::partition::stats::proofs::lemma_counted_same(before.child(p), after.child(p));
    crate::partition::stats::proofs::lemma_counted_update(
        before.children@,
        p as int,
        after.children@[p as int],
    );
    assert(pre.partitions[p] == before.child_view(p));
    assert(before.vps.hypercall_page(p) == lin.partitions[p].hypercall_page);
    if regs.dom().disjoint(page_registers()) {
        // A write of none of the synthetic MSRs' registers keeps them.
        assert(page_registers().contains(HYPERCALL as nat));
        assert(page_registers().contains(GUEST_OS_ID as nat));
        assert(page_registers().contains(REFERENCE_TSC as nat));
        assert(set_page(before.vps.hypercall_page(p), regs) == before.vps.hypercall_page(p));
    }
    assert(lin.vp(v) == vp);
    assert(lin.with_vp(v, x).partitions[p].vps =~= written.partitions[p].vps);
    assert(lin.with_vp(v, x).partitions =~= written.partitions);
    assert(post.partitions.dom() =~= pre.partitions.dom());
    assert forall|q: PartitionId| #[trigger] after.live(q) == before.live(q) by {}
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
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
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId, i: nat|
        #![trigger after.vps.vps(q)[i]]
        after.vps.vps(q).contains_key(i) implies after.vps.vps(q)[i].run is Idle && i < MAX_VPS
        && stage_b(after.vps.vps(q)[i]) == after.child(q).apic by {
        assert(before.live(q));
        if q != p || i != v.index {
            assert(before.vps.vps(q)[i] == after.vps.vps(q)[i]);
        }
    }
    assert forall|q: PartitionId|
        #![trigger after.vps.tsc_offset(q)]
        after.live(q) implies after.vps.tsc_offset(q) == tsc_offset_of(
        after.child(q).tsc_offset,
    ) by {
        if q != p {
            assert(before.live(q));
            assert(before.vps.tsc_offset(q) == tsc_offset_of(before.child(q).tsc_offset));
        }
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
            assert(post.partitions[q].hypercall_page == after.vps.hypercall_page(q));
            if offset is Some {
                assert(post.partitions[q].props =~= props(
                    after.child(q).tsc_offset,
                    after.child(q).apic_frequency,
                ));
            }
        } else {
            assert(after.child(q) == before.child(q));
        }
    }
    crate::partition::coverage::lemma_covers_kept(before, after);
    crate::partition::pool_side::lemma_hidden_kept(before, after);
    crate::partition::o1::table::lemma_discs_kept(before, after);
    crate::partition::o1::release::lemma_unreached_kept(before, after);
    crate::partition::o1::drops::lemma_drops_kept(before, after);
}

/// A table whose VP directory changed only VP `v`, to `vp`, with the same run state and stage,
/// refines `pre` with the VP so.
pub(super) proof fn lemma_vp_changed<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    v: VpRef,
    vp: Vp,
)
    requires
        before.refines(pre),
        before.live(v.partition),
        before.vps.vps(v.partition).contains_key(v.index),
        after == (Partitions { vps: after.vps, ..before }),
        only_vps(before.vps, after.vps, v.partition),
        after.vps.vps(v.partition) == before.vps.vps(v.partition).insert(v.index, vp),
        vp.run == before.vps.vps(v.partition)[v.index].run,
        stage_b(vp) == stage_b(before.vps.vps(v.partition)[v.index]),
    ensures
        after.refines(pre.with_vp(v, vp)),
        crate::partition::o1::call::kept(after, before),
{
    let p = v.partition;
    assert(pre.partitions[p] == before.child_view(p));
    assert(after.vps.vps(p).dom() =~= before.vps.vps(p).dom());
    lemma_vps_changed(before, after, pre, p);
}

/// Changing one child's VP views, but not its membership, run states or stage, replaces just its
/// VP map in the table's model. Setup delivery may update several of these VPs in one call.
pub(super) proof fn lemma_vps_changed<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
)
    requires
        before.refines(pre),
        before.live(p),
        after == (Partitions { vps: after.vps, ..before }),
        only_vps(before.vps, after.vps, p),
        after.vps.vps(p).dom() == before.vps.vps(p).dom(),
        forall|i: nat| #[trigger]
            after.vps.vps(p).contains_key(i) ==> {
                &&& after.vps.vps(p)[i].run == before.vps.vps(p)[i].run
                &&& stage_b(after.vps.vps(p)[i]) == stage_b(before.vps.vps(p)[i])
            },
    ensures
        after.refines(
            pre.with_partition(p, Partition { vps: after.vps.vps(p), ..pre.partitions[p] }),
        ),
        crate::partition::o1::call::kept(after, before),
{
    crate::partition::o1::call::lemma_kept_root(before, after);
    let post = pre.with_partition(p, Partition { vps: after.vps.vps(p), ..pre.partitions[p] });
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
    assert forall|q: PartitionId|
        #![trigger after.vps.vps(q)]
        after.vps.vps(q).is_empty() implies after.vps.metadata(q).is_empty() by {
        assert(before.vps.vps(q).is_empty());
    }
    assert forall|q: PartitionId| #![trigger after.vps.vps(q)] !after.live(q) implies after.vps.vps(
        q,
    ).is_empty() by {
        assert(!before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId, i: nat|
        #![trigger after.vps.vps(q)[i]]
        after.vps.vps(q).contains_key(i) implies after.vps.vps(q)[i].run is Idle && i < MAX_VPS
        && stage_b(after.vps.vps(q)[i]) == after.child(q).apic by {
        assert(before.vps.vps(q).contains_key(i));
        assert(before.vps.vps(q)[i].run is Idle);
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
    crate::partition::coverage::lemma_covers_kept(before, after);
    crate::partition::pool_side::lemma_hidden_kept(before, after);
    crate::partition::o1::table::lemma_discs_kept(before, after);
    crate::partition::o1::release::lemma_unreached_kept(before, after);
    crate::partition::o1::drops::lemma_drops_kept(before, after);
}

} // verus!
