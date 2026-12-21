// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T6 over child `p`'s view for the effects of valid simple calls that name `p` or one of its VPs,
//! or create `p`, a lemma per kind of call, each of which unfolds only its own kind's validity and
//! effect (`lemma_observed_effect` picks the lemma): one query over every kind took half the
//! rlimit, and two thirds under some seeds. Each takes only the facts that it uses.
use vstd::prelude::*;

use super::*;

verus! {

/// CreatePartition of `p` acts alike on states that `p` can't tell apart: `p` starts alike in both.
pub proof fn lemma_effect_create(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        keeps_view(s1, s2, p),
        call is CreatePartition,
        out == (Output::Partition { id: p }),
    ensures
        keeps_view(effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len), p),
{
    let (t1, t2) = (effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len));
    lemma_view_parts(s1, s2, t1, t2, p);
}

/// DeletePartition of `p` acts alike on states that `p` can't tell apart: `p`, its domains, and
/// the devices that use them go in both.
pub proof fn lemma_effect_delete_partition(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        keeps_view(s1, s2, p),
        call == (Call::DeletePartition { partition: p }),
    ensures
        keeps_view(effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len), p),
{
    let (t1, t2) = (effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len));
    assert(t1.cpus.dom() =~= s1.cpus.dom());
    assert(t2.cpus.dom() =~= s2.cpus.dom());
    assert forall|c: CpuId| #[trigger] runs_vp_of(t2, c, p) == runs_vp_of(t1, c, p) by {
        assert(runs_vp_of(s2, c, p) == runs_vp_of(s1, c, p));
    }
    assert forall|c: CpuId| #[trigger] runs_vp_of(t1, c, p) implies t2.cpus[c].mode
        == t1.cpus[c].mode by {
        assert(t1.cpus[c].mode == s1.cpus[c].mode);
        assert(runs_vp_of(s1, c, p));
        assert(runs_vp_of(s2, c, p));
        assert(t2.cpus[c].mode == s2.cpus[c].mode);
    }
    assert forall|d: DomainId| #[trigger] domain_of(t2, d, p) == domain_of(t1, d, p) by {}
    assert forall|dev: DeviceId| #[trigger] device_of(t2, dev, p) == device_of(t1, dev, p) by {
        if t1.devices.contains_key(dev) {
            assert(!domain_of(t1, t1.devices[dev], p));
        }
        if t2.devices.contains_key(dev) {
            assert(!domain_of(t2, t2.devices[dev], p));
        }
    }
    assert forall|r: IrqRoute| r.target.partition == p implies (#[trigger] t2.routes.contains(r)
        == t1.routes.contains(r)) by {
        assert(s2.routes.contains(r) == s1.routes.contains(r));
    }
}

/// SetProperty, SetMsrPolicy, SetHypercallPolicy, and FinalizePartition of `p` act alike on states
/// that `p` can't tell apart: each sets a field of `p`'s partition to the call's input.
pub proof fn lemma_effect_partition(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        keeps_view(s1, s2, p),
        valid(s1, call),
        names(call, p),
        call is SetProperty || call is SetMsrPolicy || call is SetHypercallPolicy
            || call is FinalizePartition,
    ensures
        keeps_view(effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len), p),
{
    let (t1, t2) = (effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len));
    lemma_view_with_partition(s1, s2, p, t1.partitions[p], t2.partitions[p]);
}

/// CreateVp, SetVpCpuid, and AssertInterrupt of a VP of `p` act alike on states that `p` can't tell
/// apart: each replaces the VP with one that the call's inputs and the VP's own state give.
pub proof fn lemma_effect_vp(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        keeps_view(s1, s2, p),
        valid(s1, call),
        names(call, p),
        call is CreateVp || call is SetVpCpuid || call is AssertInterrupt,
    ensures
        keeps_view(effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len), p),
{
    let t1 = effect(s1, cpu, call, out, len);
    match call {
        Call::CreateVp { vp, .. }
        | Call::SetVpCpuid { vp, .. }
        | Call::AssertInterrupt { vp, .. } => {
            assert(s2.vp(vp) == s1.vp(vp));
            lemma_view_with_vp(s1, s2, p, vp, t1.vp(vp));
        },
        _ => {},
    }
}

/// DeleteVp of a VP of `p` acts alike on states that `p` can't tell apart: the VP and the routes to
/// it go in both.
pub proof fn lemma_effect_delete_vp(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        keeps_view(s1, s2, p),
        valid(s1, call),
        names(call, p),
        call is DeleteVp,
    ensures
        keeps_view(effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len), p),
{
    let (t1, t2) = (effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len));
    let (u1, u2) = (s1.with_partition(p, t1.partitions[p]), s2.with_partition(p, t2.partitions[p]));
    lemma_view_with_partition(s1, s2, p, t1.partitions[p], t2.partitions[p]);
    assert forall|r: IrqRoute| r.target.partition == p implies (#[trigger] t2.routes.contains(r)
        == t1.routes.contains(r)) by {
        assert(u2.routes.contains(r) == u1.routes.contains(r));
    }
    assert forall|c: CpuId| #[trigger] runs_vp_of(t2, c, p) == runs_vp_of(t1, c, p) by {
        assert(runs_vp_of(u2, c, p) == runs_vp_of(u1, c, p));
    }
    assert forall|c: CpuId| #[trigger] runs_vp_of(t1, c, p) implies t2.cpus[c].mode
        == t1.cpus[c].mode by {
        assert(runs_vp_of(u1, c, p));
    }
    assert forall|d: DomainId| #[trigger] domain_of(t2, d, p) == domain_of(t1, d, p) by {
        assert(domain_of(u2, d, p) == domain_of(u1, d, p));
    }
    assert forall|d: DomainId| #[trigger] domain_of(t1, d, p) implies t2.domains[d]
        == t1.domains[d] by {
        assert(domain_of(u1, d, p));
    }
    assert forall|dev: DeviceId| #[trigger] device_of(t2, dev, p) == device_of(t1, dev, p) by {
        assert(device_of(u2, dev, p) == device_of(u1, dev, p));
    }
    assert forall|dev: DeviceId| #[trigger] device_of(t1, dev, p) implies t2.devices[dev]
        == t1.devices[dev] by {
        assert(device_of(u1, dev, p));
    }
}

/// SetVpState of a VP of `p` acts alike on states that `p` can't tell apart: it replaces the VP's
/// registers, activity, and events with ones that the call's inputs and the VP's own state give,
/// and may set `p`'s TSC offset and hypercall page from them.
pub proof fn lemma_effect_set_vp_state(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        keeps_view(s1, s2, p),
        valid(s1, call),
        names(call, p),
        call is SetVpState,
    ensures
        keeps_view(effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len), p),
{
    let (t1, t2) = (effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len));
    match call {
        Call::SetVpState { vp, regs, activity } => {
            assert(s2.vp(vp) == s1.vp(vp));
            let (u1, u2) = (s1.with_vp(vp, t1.vp(vp)), s2.with_vp(vp, t2.vp(vp)));
            lemma_view_with_vp(s1, s2, p, vp, t1.vp(vp));
            if regs.contains_key(crate::hypercall::vp::tsc_register()) || !regs.dom().disjoint(
                crate::hypercall::vp::page_registers(),
            ) {
                assert(t1.partitions =~= u1.partitions.insert(p, t1.partitions[p]));
                assert(t2.partitions =~= u2.partitions.insert(p, t2.partitions[p]));
                lemma_view_with_partition(u1, u2, p, t1.partitions[p], t2.partitions[p]);
            }
        },
        _ => {},
    }
}

} // verus!
