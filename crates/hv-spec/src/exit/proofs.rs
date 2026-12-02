// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::invariant::*;
use crate::state::proofs::*;

verus! {

/// Returning to the root preserves the invariant: the child VP becomes idle, and the CPU
/// enters the root only after it flushes the root's stale translations.
proof fn lemma_to_root(s: State, cpu: CpuId, exit: Exit, info: ExitInfo)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
    ensures
        inv(to_root(s, cpu, exit, info)),
{
    let v = s.running(cpu);
    let r = VpRef { partition: ROOT, index: cpu };
    let t = to_root(s, cpu, exit, info);
    lemma_running(s, cpu);
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.partitions[v.partition].vps.dom() =~= s.partitions[v.partition].vps.dom());
    assert(t.partitions[ROOT].vps.dom() =~= s.partitions[ROOT].vps.dom());
    assert(t.cpus.dom() =~= s.cpus.dom());
    // `to_root` changes only VPs and CPUs, so no frame or address space changes.
    assert(t.frames == s.frames);
    lemma_shared_kept(s, t);
    assert forall|c: CpuId, p: PartitionId|
        t.cpus.contains_key(c) implies #[trigger] t.cpus[c].flushed_gen(p) <= t.last_gen by {
        assert(s.cpus[c].flushed_gen(p) <= s.last_gen);
        assert(s.partitions[ROOT].ept_gen <= s.last_gen);
    }
    assert forall|c: CpuId, e: TlbEntry|
        t.cpus.contains_key(c) && #[trigger] t.cpus[c].tlb.contains(
            e,
        ) implies t.partitions.contains_key(e.partition) by {
        assert(s.cpus[c].tlb.contains(e));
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
    assert forall|w: VpRef, e: Event|
        t.has_vp(w) && #[trigger] t.vp(w).events.contains(e) implies t.permitted_source(
        w,
        e.source,
    ) by {
        assert(s.vp(w).events.contains(e));
    }
}

pub proof fn lemma_exit(pre: State, post: State, cpu: CpuId, e: Exit, info: ExitInfo)
    requires
        inv(pre),
        exit(pre, post, cpu, e, info),
    ensures
        inv(post),
{
    let v = pre.running(cpu);
    lemma_running(pre, cpu);
    match e {
        Exit::Cpuid { leaf, subleaf } => {
            let result = cpuid_result(pre, v, leaf, subleaf);
            lemma_vp_update(
                pre,
                v,
                Vp { regs: cpuid_return(pre.vp(v).regs, result, info), ..pre.vp(v) },
            );
        },
        Exit::Init => {
            lemma_vp_update(
                pre,
                v,
                Vp {
                    regs: init_state(pre.vp(v).regs, root_cpuid(cpu, 1, 0).0),
                    activity: Activity::WaitForSipi,
                    ..pre.vp(v)
                },
            );
        },
        Exit::Sipi { vector } => {
            lemma_vp_update(
                pre,
                v,
                Vp {
                    regs: sipi_state(pre.vp(v).regs, vector),
                    activity: Activity::Active,
                    ..pre.vp(v)
                },
            );
        },
        Exit::Mmio { .. }
        | Exit::UnknownMsr { .. }
        | Exit::ExternalInterrupt
        | Exit::Nmi
        | Exit::TripleFault
        | Exit::PortIo
        | Exit::Hlt
        | Exit::Deliverable
        | Exit::Yield => {
            lemma_to_root(pre, cpu, e, info);
        },
        Exit::Vmcall => {
            if v.partition == ROOT {
                let policy = pre.partitions[v.partition].policy;
                lemma_vp_update(
                    pre,
                    v,
                    Vp { regs: handled_effect(e, info, pre.vp(v).regs, policy), ..pre.vp(v) },
                );
            } else {
                lemma_to_root(pre, cpu, e, info);
            }
        },
        _ => {
            let policy = pre.partitions[v.partition].policy;
            lemma_vp_update(
                pre,
                v,
                Vp { regs: handled_effect(e, info, pre.vp(v).regs, policy), ..pre.vp(v) },
            );
        },
    }
}

pub proof fn lemma_inject(pre: State, post: State, cpu: CpuId, e: Event)
    requires
        inv(pre),
        inject(pre, post, cpu, e),
    ensures
        inv(post),
{
    let v = pre.running(cpu);
    lemma_running(pre, cpu);
    lemma_vp_update(
        pre,
        v,
        Vp { regs: injected(pre.vp(v).regs, e), events: pre.vp(v).events.remove(e), ..pre.vp(v) },
    );
}

} // verus!
