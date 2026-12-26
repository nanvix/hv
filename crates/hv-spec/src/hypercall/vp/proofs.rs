// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::invariant::*;
use crate::state::proofs::*;

pub mod cpuid;

verus! {

pub proof fn lemma_create(s: State, v: VpRef, run_page: Set<Frame>)
    requires
        inv(s),
        s.is_child(v.partition),
        !s.has_vp(v),
        run_page_valid(s, run_page),
    ensures
        inv(create(s, v, run_page)),
{
    let t = create(s, v, run_page);
    assert(t.partitions.dom() =~= s.partitions.dom());
    lemma_shared_kept(s, t);
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_kept(s, t);
    }
    // The new VP has no events, and the others keep theirs.
    assert forall|w: VpRef, e: Event|
        t.has_vp(w) && #[trigger] t.vp(w).events.contains(e) implies t.permitted_source(
        w,
        e.source,
    ) by {
        if w != v {
            assert(s.vp(w).events.contains(e));
        }
    }
    // The new VP's run page is root-owned RAM (`run_page_valid`); the others keep theirs.
    assert forall|w: VpRef, f: Frame|
        t.has_vp(w) && #[trigger] t.vp(w).run_page.contains(f) implies t.frames.contains_key(f)
        && t.frames[f] is Root by {
        if w != v {
            assert(s.vp(w).run_page.contains(f));
        }
    }
}

pub proof fn lemma_delete(s: State, v: VpRef)
    requires
        inv(s),
        idle_child_vp(s, v),
    ensures
        inv(delete(s, v)),
{
    let t = delete(s, v);
    assert(t.partitions.dom() =~= s.partitions.dom());
    lemma_shared_kept(s, t);
    lemma_run_pages_kept(s, t);
    lemma_events_kept(s, t);
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_kept(s, t);
    }
}

pub proof fn lemma_dispatch(s: State, cpu: CpuId, v: VpRef, len: nat)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Root,
        idle_child_vp(s, v),
        s.partitions[v.partition].phase is Finalized,
    ensures
        inv(dispatch(s, cpu, v, len)),
{
    crate::exit::proofs::lemma_fresh(s, v);
    lemma_enter(crate::exit::flush::fresh(s, v), cpu, v, len);
}

pub proof fn lemma_enter(s: State, cpu: CpuId, v: VpRef, len: nat)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Root,
        idle_child_vp(s, v),
        s.partitions[v.partition].phase is Finalized,
    ensures
        inv(enter(s, cpu, v, len)),
{
    let t = enter(s, cpu, v, len);
    let p = v.partition;
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.partitions[p].vps.dom() =~= s.partitions[p].vps.dom());
    assert(t.cpus.dom() =~= s.cpus.dom());
    lemma_shared_kept(s, t);
    lemma_run_pages_kept(s, t);
    lemma_events_kept(s, t);
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_kept(s, t);
    }
    assert forall|c: CpuId, q: PartitionId|
        t.cpus.contains_key(c) implies #[trigger] t.cpus[c].flushed_gen(q) <= t.last_gen by {
        assert(s.cpus[c].flushed_gen(q) <= s.last_gen);
        assert(s.partitions[p].ept_gen <= s.last_gen);
    }
    assert forall|c: CpuId, e: TlbEntry|
        t.cpus.contains_key(c) && #[trigger] t.cpus[c].tlb.contains(e) && !t.tlb_current(
            e,
        ) implies {
        &&& t.running(c).partition != e.partition
        &&& t.partitions.contains_key(e.partition) ==> t.cpus[c].flushed_gen(e.partition)
            < t.partitions[e.partition].ept_gen
    } by {
        assert(s.cpus[c].tlb.contains(e));
        assert(s.tlb_current(e) == t.tlb_current(e));
    }
}

pub proof fn lemma_take_inputs(s: State, v: VpRef, dirty: Regs, event: Option<nat>, window: bool)
    requires
        inv(s),
        idle_child_vp(s, v),
        event matches Some(vector) ==> vector == 2 || 16 <= vector <= 255,
    ensures
        inv(take_inputs(s, v, dirty, event, window)),
        idle_child_vp(take_inputs(s, v, dirty, event, window), v),
        take_inputs(s, v, dirty, event, window).partitions[v.partition].phase
            == s.partitions[v.partition].phase,
        take_inputs(s, v, dirty, event, window).cpus == s.cpus,
{
    let events = input_events(s.partitions[v.partition].apic, s.vp(v).events, event);
    crate::invariant::pic::lemma_input_pic(s.partitions[v.partition].apic, s.vp(v).events, event);
    lemma_vp_update(
        s,
        v,
        Vp { regs: s.vp(v).regs.union_prefer_right(dirty), events, window, ..s.vp(v) },
    );
}

/// Applying a VP's latches preserves the invariant: only the VP's registers, activity, and events
/// change, and its events only lose some.
/// DispatchVp's check of the state that a VP's latches give (`latched_valid`) reads only the
/// platform, the stage of the VP's partition, and the VP itself.
pub proof fn lemma_latched_valid_same(
    a: State,
    b: State,
    v: VpRef,
    dirty: Regs,
    event: Option<nat>,
    window: bool,
)
    requires
        a.platform == b.platform,
        a.partitions[v.partition].apic == b.partitions[v.partition].apic,
        a.vp(v) == b.vp(v),
    ensures
        latched_valid(a, v, dirty, event, window) == latched_valid(b, v, dirty, event, window),
{
    reveal(latched_valid);
    reveal(init_applied);
    let (x, y) = (take_inputs(a, v, dirty, event, window), take_inputs(b, v, dirty, event, window));
    assert(x.vp(v) == y.vp(v));
    assert(cpuid_result(x, v, 1, 0) == cpuid_result(y, v, 1, 0));
    assert(init_applied(x, v) == init_applied(y, v));
}

pub proof fn lemma_apply_latches(s: State, v: VpRef)
    requires
        inv(s),
        idle_child_vp(s, v),
    ensures
        inv(apply_latches(s, v)),
        idle_child_vp(apply_latches(s, v), v),
        apply_latches(s, v).partitions[v.partition].phase == s.partitions[v.partition].phase,
        apply_latches(s, v).cpus == s.cpus,
{
    if s.partitions[v.partition].apic {
        reveal(init_applied);
        reveal(sipi_applied);
        let vp = sipi_applied(init_applied(s, v));
        assert(vp.events.subset_of(s.vp(v).events));
        lemma_vp_update(s, v, vp);
    }
}

/// DispatchVp's decision for a stage B VP that sleeps preserves the invariant: it enters the VP
/// active (`lemma_dispatch`), or returns at once, changing only the VP's window request and the
/// root VP's registers.
pub proof fn lemma_halt_now(s: State, cpu: CpuId, v: VpRef, decision: Halt, len: nat)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Root,
        idle_child_vp(s, v),
        s.partitions[v.partition].phase is Finalized,
    ensures
        inv(halt_now(s, cpu, v, decision, len)),
{
    if decision is Wake {
        let w = Vp { activity: Activity::Active, ..s.vp(v) };
        lemma_vp_update(s, v, w);
        lemma_dispatch(s.with_vp(v, w), cpu, v, len);
    } else {
        lemma_return_now(s, cpu, v, decision, len);
    }
}

/// DispatchVp's return without entering a stage B VP preserves the invariant: only the VP's
/// window request and the root VP's registers change.
proof fn lemma_return_now(s: State, cpu: CpuId, v: VpRef, decision: Halt, len: nat)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.cpus[cpu].mode is Root,
        idle_child_vp(s, v),
        !(decision is Wake),
    ensures
        inv(halt_now(s, cpu, v, decision, len)),
{
    let r = VpRef { partition: ROOT, index: cpu };
    let kept = s.with_vp(v, Vp { window: false, ..s.vp(v) });
    lemma_vp_update(s, v, Vp { window: false, ..s.vp(v) });
    crate::state::proofs::lemma_running(s, cpu);
    assert(kept.vp(r) == s.vp(r));
    lemma_vp_update(
        kept,
        r,
        Vp { regs: halt_now(s, cpu, v, decision, len).vp(r).regs, ..kept.vp(r) },
    );
    assert(halt_now(s, cpu, v, decision, len) == kept.with_vp(
        r,
        Vp { regs: halt_now(s, cpu, v, decision, len).vp(r).regs, ..kept.vp(r) },
    ));
}

/// Changing a partition's properties preserves the invariant, which doesn't read them.
pub proof fn lemma_props_update(s: State, p: PartitionId, props: Map<nat, int>)
    requires
        inv(s),
        s.partitions.contains_key(p),
    ensures
        inv(s.with_partition(p, Partition { props, ..s.partitions[p] })),
{
    let t = s.with_partition(p, Partition { props, ..s.partitions[p] });
    assert(t.partitions.dom() =~= s.partitions.dom());
    lemma_shared_kept(s, t);
    lemma_run_pages_kept(s, t);
    lemma_events_kept(s, t);
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_vps(s, t);
    }
    crate::hypercall::memory::proofs::lemma_children_kept(s, t);
}

pub proof fn lemma_set_state(s: State, v: VpRef, regs: Regs, activity: Activity, offset: int)
    requires
        inv(s),
        idle_child_vp(s, v),
    ensures
        inv(set_state(s, v, regs, activity, offset)),
{
    let apic = s.partitions[v.partition].apic;
    let stored = if apic {
        crate::abi::apic::kept(regs)
    } else {
        crate::abi::held::kept(regs)
    };
    let events = if apic {
        crate::abi::apic::set_irr(crate::abi::latched::write(s.vp(v).events, regs), regs)
    } else {
        crate::abi::held::write(s.vp(v).events, regs)
    };
    let vp = Vp {
        regs: s.vp(v).regs.union_prefer_right(own_regs(stored).remove(tsc_register())),
        activity,
        events,
        ..s.vp(v)
    };
    // The VMM's events are a child's own (T5), and the others were the VP's, the PIC's among them.
    assert forall|e: Event| #[trigger] vp.events.contains(e) implies s.permitted_source(v, e.source)
        && (e.source is Pic ==> s.vp(v).events.contains(e)) by {
        broadcast use vstd::set::Set::lemma_map_by_contains;

        if !s.vp(v).events.contains(e) {
            // The call wrote it, as a latch or in the IRR's words.
            reveal(crate::abi::latched::write);
            assert(e.source == IrqSource::Vmm);
        }
    }
    lemma_vp_update(s, v, vp);
    let t = s.with_vp(v, vp);
    let u = if regs.contains_key(tsc_register()) {
        let props = t.partitions[v.partition].props.insert(
            crate::hypercall::partition::tsc_offset_property(),
            offset,
        );
        lemma_props_update(t, v.partition, props);
        t.with_partition(v.partition, Partition { props, ..t.partitions[v.partition] })
    } else {
        t
    };
    if !regs.dom().disjoint(page_registers()) {
        let part = u.partitions[v.partition];
        crate::exit::proofs::lemma_part_update(
            u,
            v.partition,
            Partition { hypercall_page: set_page(part.hypercall_page, regs), ..part },
        );
    }
}

/// A stage B SetVpState that names the latched INIT and SIPI leaves the ones that its value sets
/// (`abi::latched::events`), so none for 0, which the decoding writes with the internal activity
/// state and with the `APIC` state. Any other keeps each of them, a SIPI with its vector. So the VP
/// is `exit::latched` after it exactly when the value sets one, or, without the register, when it
/// was: the IRR's words that the call writes stand for vectors below 256, which no latch has.
pub proof fn lemma_set_state_latches(
    s: State,
    v: VpRef,
    regs: Regs,
    activity: Activity,
    offset: int,
)
    requires
        s.has_vp(v),
        s.partitions[v.partition].apic,
    ensures
        ({
            let (was, now) = (s.vp(v), set_state(s, v, regs, activity, offset).vp(v));
            let latched = crate::abi::reg(hv_abi_verus::register::register_name::LATCHED_INIT_SIPI);
            let value = regs[latched];
            if regs.contains_key(latched) {
                &&& forall|e: Event| #[trigger]
                    now.events.contains(e) && (is_init(e) || is_sipi(e))
                        <==> crate::abi::latched::events(value).contains(e)
                &&& crate::exit::latched(now) <==> crate::abi::latched::sets_init(value)
                    || crate::abi::latched::sets_sipi(value) is Some
            } else {
                &&& forall|e: Event|
                    #![trigger now.events.contains(e)]
                    #![trigger was.events.contains(e)]
                    is_init(e) || is_sipi(e) ==> (now.events.contains(e) <==> was.events.contains(
                        e,
                    ))
                &&& crate::exit::latched(now) <==> crate::exit::latched(was)
            }
        }),
{
    broadcast use vstd::set::Set::lemma_map_by_contains;

    reveal(crate::abi::latched::write);
    let (was, now) = (s.vp(v), set_state(s, v, regs, activity, offset).vp(v));
    let latched = crate::abi::reg(hv_abi_verus::register::register_name::LATCHED_INIT_SIPI);
    let value = regs[latched];
    let left = crate::abi::latched::write(was.events, regs);
    assert(now.events == crate::abi::apic::set_irr(left, regs));
    // The IRR's words neither add nor drop a latch, whose vector is above theirs.
    assert forall|e: Event| is_init(e) || is_sipi(e) implies #[trigger] now.events.contains(e)
        == left.contains(e) by {}
    if regs.contains_key(latched) {
        if crate::abi::latched::sets_init(value) {
            let init = Event { source: IrqSource::Vmm, vector: crate::exit::INIT_SIGNAL };
            assert(now.events.contains(init));
        }
        if let Some(vector) = crate::abi::latched::sets_sipi(value) {
            let sipi = Event { source: IrqSource::Vmm, vector: SIPI_SIGNAL + vector };
            assert(is_sipi(sipi) && now.events.contains(sipi));
        }
    } else if crate::exit::latched(was) {
        let e = choose|e: Event| #[trigger] was.events.contains(e) && (is_init(e) || is_sipi(e));
        assert(now.events.contains(e));
    }
}

pub proof fn lemma_set_cpuid(s: State, v: VpRef, entries: Map<CpuidKey, (nat, nat, nat, nat)>)
    requires
        inv(s),
        s.has_vp(v),
    ensures
        inv(set_cpuid(s, v, entries)),
{
    let cpuid = s.vp(v).cpuid.union_prefer_right(entries);
    let regs = s.vp(v).regs.remove_keys(cpuid_reset_regs(s.vp(v).cpuid, cpuid));
    lemma_vp_update(s, v, Vp { cpuid, regs, ..s.vp(v) });
}

pub proof fn lemma_assert_interrupt(s: State, v: VpRef, vector: nat, out: Output)
    requires
        inv(s),
        s.is_child(v.partition),
        s.has_vp(v),
    ensures
        inv(assert_interrupt(s, v, vector, out)),
{
    let e = Event { source: IrqSource::Vmm, vector };
    crate::env::proofs::lemma_received(s, v, e, assertion_receipt(out));
}

/// Global disable takes a stage B VP off the IPI bus, not off its VMM's NMI path.
pub proof fn lemma_disabled_nmis(s: State, post: State, cpu: CpuId, v: VpRef, receipt: Receipt)
    requires
        s.partitions[v.partition].apic,
        !crate::abi::apic::enabled(s.vp(v).regs),
        crate::env::ipi(s, post, cpu, v, crate::system::IpiKind::Nmi, receipt),
    ensures
        post.vp(v) == s.vp(v),
        crate::hypercall::output(
            s,
            crate::hypercall::Call::AssertInterrupt { vp: v, vector: 2, level: false },
            Output::None,
        ),
        assert_interrupt(s, v, 2, Output::None) == crate::env::pend(
            s,
            v,
            Event { source: IrqSource::Vmm, vector: 2 },
        ),
{
}

} // verus!
