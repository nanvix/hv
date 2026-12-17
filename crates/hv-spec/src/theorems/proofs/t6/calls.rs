// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T6 for simple calls: a call reads and writes only the registers of the VP that it names, which
//! the root, its caller, may read by design, and the root VP's own.
use vstd::prelude::*;

use super::*;

verus! {

/// The root VP's return from VMCALL keeps states agreeing: the root is outside every child.
pub proof fn lemma_t6_returned(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    outcome: Outcome,
    len: nat,
)
    requires
        inv(s1),
        p != ROOT,
        agree(s1, s2, p),
        s1.cpus.contains_key(cpu),
    ensures
        agree(returned(s1, cpu, outcome, len), returned(s2, cpu, outcome, len), p),
{
    let r = VpRef { partition: ROOT, index: cpu };
    assert(s1.partitions[ROOT].vps.contains_key(cpu));
    lemma_agree_vp(s1, s2, p, r);
    let (r1, r2) = (
        vmcall_return(s1.vp(r).regs, outcome, len),
        vmcall_return(s2.vp(r).regs, outcome, len),
    );
    lemma_agree_regs(s1, s2, p, r, r1, r2);
}

/// Partitions that agree still agree once they lose the same VP.
pub proof fn lemma_part_agree_remove(a: Partition, b: Partition, foreign: bool, i: VpIndex)
    requires
        part_agree(a, b, foreign),
    ensures
        part_agree(
            Partition { vps: a.vps.remove(i), ..a },
            Partition { vps: b.vps.remove(i), ..b },
            foreign,
        ),
{
    assert(a.vps.remove(i).dom() =~= b.vps.remove(i).dom());
}

/// SetVpState keeps states agreeing: it writes the registers that it names to the VP, the TSC
/// offset to the VP's partition, and the hypercall page's registers to its page, which is
/// registers too outside `p`.
pub proof fn lemma_t6_set_state(
    s1: State,
    s2: State,
    p: PartitionId,
    vp: VpRef,
    regs: Regs,
    activity: Activity,
    offset: int,
)
    requires
        agree(s1, s2, p),
        s1.has_vp(vp),
    ensures
        agree(
            vp::set_state(s1, vp, regs, activity, offset),
            vp::set_state(s2, vp, regs, activity, offset),
            p,
        ),
{
    let (u1, u2) = (s1.vp(vp), s2.vp(vp));
    let set = vp::own_regs(regs).remove(vp::tsc_register());
    lemma_agree_vp(s1, s2, p, vp);
    let (x1, x2) = (
        Vp { regs: u1.regs.union_prefer_right(set), activity, ..u1 },
        Vp { regs: u2.regs.union_prefer_right(set), activity, ..u2 },
    );
    lemma_agree_with_vp(s1, s2, p, vp, x1, x2);
    let (w1, w2) = (s1.with_vp(vp, x1), s2.with_vp(vp, x2));
    let q = vp.partition;
    let (y1, y2) = if regs.contains_key(vp::tsc_register()) {
        // Writing the TSC sets the partition's TSC offset, which the call's output reports.
        lemma_agree_part(w1, w2, p, q);
        let (a, b) = (w1.partitions[q], w2.partitions[q]);
        let prop = partition::tsc_offset_property();
        let (a2, b2) = (
            Partition { props: a.props.insert(prop, offset), ..a },
            Partition { props: b.props.insert(prop, offset), ..b },
        );
        lemma_agree_with_partition(w1, w2, p, q, a2, b2);
        (w1.with_partition(q, a2), w2.with_partition(q, b2))
    } else {
        (w1, w2)
    };
    if !regs.dom().disjoint(vp::page_registers()) {
        lemma_agree_part(y1, y2, p, q);
        let (c, d) = (y1.partitions[q], y2.partitions[q]);
        lemma_agree_with_partition(
            y1,
            y2,
            p,
            q,
            Partition { hypercall_page: vp::set_page(c.hypercall_page, regs), ..c },
            Partition { hypercall_page: vp::set_page(d.hypercall_page, regs), ..d },
        );
    }
}

/// Applying a VP's latches keeps states agreeing: they and the VP's activity, which decide what
/// they do, are outside its registers, and the registers that they give the VP depend only on the
/// VP. They keep the CPUs and every VP `w`.
proof fn lemma_agree_latches(s1: State, s2: State, p: PartitionId, v: VpRef, w: VpRef)
    requires
        agree(s1, s2, p),
        s1.has_vp(v),
        s1.has_vp(w),
    ensures
        agree(vp::apply_latches(s1, v), vp::apply_latches(s2, v), p),
        vp::apply_latches(s1, v).cpus == s1.cpus,
        vp::apply_latches(s1, v).has_vp(v),
        vp::apply_latches(s1, v).has_vp(w),
{
    lemma_agree_vp(s1, s2, p, v);
    lemma_agree_part(s1, s2, p, v.partition);
    if s1.partitions[v.partition].apic {
        reveal(vp::init_applied);
        reveal(vp::sipi_applied);
        let (i1, i2) = (vp::init_applied(s1, v), vp::init_applied(s2, v));
        if v.partition == p {
            assert(s2.vp(v) == s1.vp(v));
            assert(crate::exit::cpuid_result(s2, v, 1, 0) == crate::exit::cpuid_result(
                s1,
                v,
                1,
                0,
            ));
        }
        assert(vp_agree(i1, i2, v.partition != p));
        let (j1, j2) = (vp::sipi_applied(i1), vp::sipi_applied(i2));
        assert(vp_agree(j1, j2, v.partition != p));
        lemma_agree_with_vp(s1, s2, p, v, j1, j2);
    }
}

/// DispatchVp's effect keeps states agreeing: it takes the VMM's inputs into the VP and applies its
/// latches, and then enters the VP (`lemma_t6_enter`) or, for a stage B VP that sleeps, does what
/// the call's output says (`lemma_t6_halt_now`).
#[verifier::spinoff_prover]
proof fn lemma_t6_dispatch(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        p != ROOT,
        agree(s1, s2, p),
        s1.cpus.contains_key(cpu),
        s1.has_vp(VpRef { partition: ROOT, index: cpu }),
        valid(s1, call),
        call is DispatchVp,
    ensures
        agree(effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len), p),
{
    // The call's validity gives the VP; its registers' checks play no part in the agreement.
    hide(vp::state_valid);
    match call {
        Call::DispatchVp { vp, dirty, event, window, .. } => {
            // The VMM's inputs, then the latches, then the entry or the return.
            let (u1, u2) = (s1.vp(vp), s2.vp(vp));
            let (x1, x2) = (
                vp::take_inputs(s1, vp, dirty, event, window),
                vp::take_inputs(s2, vp, dirty, event, window),
            );
            lemma_agree_vp(s1, s2, p, vp);
            assert(s1.partitions[vp.partition].apic == s2.partitions[vp.partition].apic);
            let (ev1, ev2) = (
                vp::input_events(s1.partitions[vp.partition].apic, u1.events, event),
                vp::input_events(s2.partitions[vp.partition].apic, u2.events, event),
            );
            lemma_agree_with_vp(
                s1,
                s2,
                p,
                vp,
                Vp { regs: u1.regs.union_prefer_right(dirty), events: ev1, window, ..u1 },
                Vp { regs: u2.regs.union_prefer_right(dirty), events: ev2, window, ..u2 },
            );
            let r = VpRef { partition: ROOT, index: cpu };
            lemma_agree_latches(x1, x2, p, vp, r);
            let (a1, a2) = (vp::apply_latches(x1, vp), vp::apply_latches(x2, vp));
            if out is Halt {
                lemma_t6_halt_now(a1, a2, p, cpu, vp, out->decision, len);
            } else {
                lemma_t6_enter(a1, a2, p, cpu, vp, len);
            }
        },
        _ => {},
    }
}

/// DispatchVp's decision for stage B VP `v`, which sleeps, keeps states agreeing: it enters the VP
/// active (`lemma_t6_enter`), or returns at once, changing only the VP's window request and the
/// root VP's registers, which are outside every child.
proof fn lemma_t6_halt_now(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    v: VpRef,
    decision: crate::exit::Halt,
    len: nat,
)
    requires
        p != ROOT,
        agree(s1, s2, p),
        v.partition != ROOT,
        s1.has_vp(v),
        s1.has_vp(VpRef { partition: ROOT, index: cpu }),
        s1.cpus.contains_key(cpu),
    ensures
        agree(vp::halt_now(s1, cpu, v, decision, len), vp::halt_now(s2, cpu, v, decision, len), p),
{
    let (t1, t2) = (
        vp::halt_now(s1, cpu, v, decision, len),
        vp::halt_now(s2, cpu, v, decision, len),
    );
    lemma_agree_vp(s1, s2, p, v);
    if decision is Wake {
        let (u1, u2) = (
            Vp { activity: Activity::Active, ..s1.vp(v) },
            Vp { activity: Activity::Active, ..s2.vp(v) },
        );
        lemma_agree_with_vp(s1, s2, p, v, u1, u2);
        lemma_t6_enter(s1.with_vp(v, u1), s2.with_vp(v, u2), p, cpu, v, len);
    } else {
        let r = VpRef { partition: ROOT, index: cpu };
        let (k1, k2) = (Vp { window: false, ..s1.vp(v) }, Vp { window: false, ..s2.vp(v) });
        lemma_agree_with_vp(s1, s2, p, v, k1, k2);
        let (w1, w2) = (s1.with_vp(v, k1), s2.with_vp(v, k2));
        assert(w1.has_vp(r));
        lemma_agree_vp(w1, w2, p, r);
        let (y1, y2) = (
            Vp { regs: t1.vp(r).regs, ..w1.vp(r) },
            Vp { regs: t2.vp(r).regs, ..w2.vp(r) },
        );
        lemma_agree_with_vp(w1, w2, p, r, y1, y2);
        assert(t1 == w1.with_vp(r, y1));
        assert(t2 == w2.with_vp(r, y2));
    }
}

/// DispatchVp's entry into VP `v` keeps states agreeing: it marks the VP fresh, and runs it on
/// `cpu`.
proof fn lemma_t6_enter(s1: State, s2: State, p: PartitionId, cpu: CpuId, v: VpRef, len: nat)
    requires
        p != ROOT,
        agree(s1, s2, p),
        s1.has_vp(v),
        s1.cpus.contains_key(cpu),
    ensures
        agree(vp::dispatch(s1, cpu, v, len), vp::dispatch(s2, cpu, v, len), p),
{
    let (t1, t2) = (vp::dispatch(s1, cpu, v, len), vp::dispatch(s2, cpu, v, len));
    let (z1, z2) = (crate::exit::flush::fresh(s1, v), crate::exit::flush::fresh(s2, v));
    lemma_agree_vp(s1, s2, p, v);
    if v.partition == p {
        assert(s1.partitions[p].vps =~= s2.partitions[p].vps);
    }
    crate::exit::proofs::lemma_fresh_shape(s1, v);
    crate::exit::proofs::lemma_fresh_shape(s2, v);
    lemma_agree_flush_shaped(s1, s2, p, v.partition, z1, z2);
    lemma_agree_vp(z1, z2, p, v);
    lemma_agree_part(z1, z2, p, v.partition);
    let run = RunState::Running { cpu };
    let (y1, y2) = (Vp { run, ..z1.vp(v) }, Vp { run, ..z2.vp(v) });
    lemma_agree_with_vp(z1, z2, p, v, y1, y2);
    lemma_agree_fields(z1.with_vp(v, y1), z2.with_vp(v, y2), p, t1, t2);
}

/// A valid call on a partition as a whole keeps states agreeing (`lemma_t6_effect`).
proof fn lemma_t6_partition_effect(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        p != ROOT,
        agree(s1, s2, p),
        s1.cpus.contains_key(cpu),
        valid(s1, call),
        call is CreatePartition || call is DeletePartition || call is SetProperty
            || call is SetMsrPolicy || call is SetHypercallPolicy || call is FinalizePartition,
    ensures
        agree(effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len), p),
{
    let (t1, t2) = (effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len));
    match call {
        Call::CreatePartition { apic } => {
            let id = out->id;
            let child = Partition {
                phase: Phase::Setup,
                props: partition::default_props(),
                policy: Policy { msrs: partition::default_msrs() },
                hypercall_policy: Set::empty(),
                hypercall_page: HypercallPage { guest_os_id: 0, msr: 0, reference_tsc: 0 },
                stale: Set::empty(),
                flushes: Map::empty(),
                aspace: Map::empty(),
                large: Set::empty(),
                vps: Map::empty(),
                ept_gen: s1.last_gen + 1,
                apic,
            };
            lemma_agree_with_partition(s1, s2, p, id, child, child);
            lemma_agree_fields(
                s1.with_partition(id, child),
                s2.with_partition(id, child),
                p,
                t1,
                t2,
            );
        },
        Call::DeletePartition { .. } => {
            assert(t1.frames =~= t2.frames);
            assert(t1.domains =~= t2.domains);
            assert(t1.devices =~= t2.devices);
            assert(t1.cpus =~= t2.cpus);
            assert(t1.partitions.dom() =~= t2.partitions.dom());
        },
        Call::SetProperty { partition, prop, value } => {
            lemma_agree_part(s1, s2, p, partition);
            let (a, b) = (s1.partitions[partition], s2.partitions[partition]);
            let (a2, b2) = (
                Partition { props: a.props.insert(prop, value), ..a },
                Partition { props: b.props.insert(prop, value), ..b },
            );
            lemma_agree_with_partition(s1, s2, p, partition, a2, b2);
        },
        Call::SetMsrPolicy { partition, msrs } => {
            lemma_agree_part(s1, s2, p, partition);
            let (a, b) = (s1.partitions[partition], s2.partitions[partition]);
            let policy = Policy { msrs };
            let (a2, b2) = (Partition { policy, ..a }, Partition { policy, ..b });
            lemma_agree_with_partition(s1, s2, p, partition, a2, b2);
        },
        Call::SetHypercallPolicy { partition, codes } => {
            lemma_agree_part(s1, s2, p, partition);
            let (a, b) = (s1.partitions[partition], s2.partitions[partition]);
            let (a2, b2) = (
                Partition { hypercall_policy: codes, ..a },
                Partition { hypercall_policy: codes, ..b },
            );
            lemma_agree_with_partition(s1, s2, p, partition, a2, b2);
        },
        Call::FinalizePartition { partition } => {
            lemma_agree_part(s1, s2, p, partition);
            let (a, b) = (s1.partitions[partition], s2.partitions[partition]);
            let phase = Phase::Finalized;
            lemma_agree_with_partition(
                s1,
                s2,
                p,
                partition,
                Partition { phase, ..a },
                Partition { phase, ..b },
            );
        },
        _ => {},
    }
}

/// A valid simple call's effect keeps states agreeing.
pub proof fn lemma_t6_effect(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        p != ROOT,
        agree(s1, s2, p),
        s1.cpus.contains_key(cpu),
        s1.has_vp(VpRef { partition: ROOT, index: cpu }),
        valid(s1, call),
    ensures
        agree(effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len), p),
{
    if call is CreatePartition || call is DeletePartition || call is SetProperty
        || call is SetMsrPolicy || call is SetHypercallPolicy || call is FinalizePartition {
        lemma_t6_partition_effect(s1, s2, p, cpu, call, out, len);
    } else {
        let (t1, t2) = (effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len));
        match call {
            Call::CreateVp { vp, run_page } => {
                let new = Vp {
                    run: RunState::Idle,
                    activity: Activity::Active,
                    regs: Map::empty(),
                    events: Set::empty(),
                    cpuid: Map::empty(),
                    run_page,
                    window: false,
                };
                lemma_agree_with_vp(s1, s2, p, vp, new, new);
            },
            Call::DeleteVp { vp } => {
                lemma_agree_part(s1, s2, p, vp.partition);
                let (a, b) = (s1.partitions[vp.partition], s2.partitions[vp.partition]);
                lemma_part_agree_remove(a, b, vp.partition != p, vp.index);
                let (a2, b2) = (
                    Partition { vps: a.vps.remove(vp.index), ..a },
                    Partition { vps: b.vps.remove(vp.index), ..b },
                );
                lemma_agree_with_partition(s1, s2, p, vp.partition, a2, b2);
                let (w1, w2) = (
                    s1.with_partition(vp.partition, a2),
                    s2.with_partition(vp.partition, b2),
                );
                lemma_agree_fields(w1, w2, p, t1, t2);
            },
            Call::DispatchVp { .. } => {
                lemma_t6_dispatch(s1, s2, p, cpu, call, out, len);
            },
            Call::SetVpState { vp, regs, activity } => {
                lemma_t6_set_state(s1, s2, p, vp, regs, activity, out->value);
            },
            Call::SetVpCpuid { vp, entries } => {
                let (u1, u2) = (s1.vp(vp), s2.vp(vp));
                let (c1, c2) = (
                    u1.cpuid.union_prefer_right(entries),
                    u2.cpuid.union_prefer_right(entries),
                );
                lemma_agree_vp(s1, s2, p, vp);
                lemma_agree_with_vp(
                    s1,
                    s2,
                    p,
                    vp,
                    Vp {
                        cpuid: c1,
                        regs: u1.regs.remove_keys(vp::cpuid_reset_regs(u1.cpuid, c1)),
                        ..u1
                    },
                    Vp {
                        cpuid: c2,
                        regs: u2.regs.remove_keys(vp::cpuid_reset_regs(u2.cpuid, c2)),
                        ..u2
                    },
                );
            },
            Call::AssertInterrupt { vp, vector, .. } => {
                lemma_agree_received(
                    s1,
                    s2,
                    p,
                    vp,
                    Event { source: IrqSource::Vmm, vector },
                    vp::assertion_receipt(out),
                );
            },
            Call::AssertVirtualInterrupt { partition, .. } => {
                lemma_agree_delivered(s1, s2, p, partition, out->took);
            },
            _ => {},
        }
    }
}

/// Delivering the VMM's interrupt alike to partition `q`'s VPs keeps states agreeing: each receiver
/// takes the same event with the same receipt in both, which gives it the same pending events, so
/// outside `p` the receivers' registers alone may differ.
proof fn lemma_agree_delivered(
    s1: State,
    s2: State,
    p: PartitionId,
    q: PartitionId,
    took: Map<VpIndex, (nat, Receipt)>,
)
    requires
        agree(s1, s2, p),
        s1.partitions.contains_key(q),
    ensures
        agree(
            s1.with_partition(q, interrupt::delivered(s1.partitions[q], q, took)),
            s2.with_partition(q, interrupt::delivered(s2.partitions[q], q, took)),
            p,
        ),
{
    reveal(interrupt::delivered);
    lemma_agree_part(s1, s2, p, q);
    let (a, b) = (s1.partitions[q], s2.partitions[q]);
    let (a2, b2) = (interrupt::delivered(a, q, took), interrupt::delivered(b, q, took));
    assert(a2.vps.dom() =~= b2.vps.dom());
    assert forall|i: VpIndex| #[trigger] a2.vps.contains_key(i) implies vp_agree(
        a2.vps[i],
        b2.vps[i],
        q != p,
    ) by {
        assert(vp_agree(a.vps[i], b.vps[i], q != p));
    }
    lemma_agree_with_partition(s1, s2, p, q, a2, b2);
}

} // verus!
