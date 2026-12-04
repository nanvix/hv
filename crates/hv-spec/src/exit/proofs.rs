// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::policy::HYPERCALL_PAGE_MSRS;

use super::*;
use crate::hypercall::fast_path::page_msrs;
use crate::hypercall::fast_path::proofs::lemma_msr_policy_plain;
use crate::invariant::*;
use crate::state::proofs::*;

verus! {

/// hv doesn't keep the hypercall page of a partition whose MSR policy holds none of its MSRs.
pub proof fn lemma_page_not_kept(part: Partition)
    requires
        page_msrs().disjoint(part.policy.msrs),
    ensures
        !keeps_page(part),
{
    let page = HYPERCALL_PAGE_MSRS@.map_values(|m: u32| m as nat);
    page.to_set_ensures();
    assert(page_msrs().contains(page[0]));
}

/// hv keeps no child's hypercall page: a child's MSR policy holds only MSRs that hv can handle
/// (`inv_policies`), and these exclude the page's MSRs until hv has the hypercall page.
pub proof fn lemma_no_page_kept(s: State, p: PartitionId)
    requires
        inv(s),
        s.is_child(p),
    ensures
        !keeps_page(s.partitions[p]),
{
    let part = s.partitions[p];
    reveal(handleable);
    lemma_msr_policy_plain(s, p, part.policy.msrs);
    assert(page_msrs().disjoint(part.policy.msrs));
    lemma_page_not_kept(part);
}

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

/// Changing the fields of a partition that the invariant doesn't read preserves it: its
/// properties, its hypercall policy and page, and its remote flushes.
pub proof fn lemma_part_update(s: State, q: PartitionId, part: Partition)
    requires
        inv(s),
        s.partitions.contains_key(q),
        part == (Partition {
            props: part.props,
            hypercall_policy: part.hypercall_policy,
            hypercall_page: part.hypercall_page,
            ..s.partitions[q]
        }),
    ensures
        inv(s.with_partition(q, part)),
{
    let t = s.with_partition(q, part);
    assert(t.partitions.dom() =~= s.partitions.dom());
    lemma_shared_kept(s, t);
    lemma_run_pages_kept(s, t);
    crate::hypercall::memory::proofs::lemma_children_kept(s, t);
}

/// A child VP's access to the hypercall page's MSRs preserves the invariant: it changes only the
/// partition's page and the VP's registers.
proof fn lemma_page_access(s: State, v: VpRef, msr: nat, write: bool, info: ExitInfo)
    requires
        inv(s),
        s.has_vp(v),
    ensures
        inv(page_access(s, v, msr, write, info)),
{
    let part = s.partitions[v.partition];
    let page = part.hypercall_page;
    let regs = s.vp(v).regs;
    let value = wrmsr_value(regs);
    if !write {
        let read = if msr == MSR_GUEST_OS_ID as nat {
            page.guest_os_id
        } else {
            page.msr
        };
        lemma_vp_update(s, v, Vp { regs: msr_read(regs, read, info), ..s.vp(v) });
    } else if msr != MSR_GUEST_OS_ID as nat && !page_write_valid(part, value) {
        lemma_vp_update(s, v, Vp { regs: msr_refused(regs, info), ..s.vp(v) });
    } else {
        let page = if msr == MSR_GUEST_OS_ID as nat {
            HypercallPage { guest_os_id: value, ..page }
        } else {
            HypercallPage { msr: value, ..page }
        };
        let t = s.with_partition(v.partition, Partition { hypercall_page: page, ..part });
        lemma_part_update(s, v.partition, Partition { hypercall_page: page, ..part });
        assert(t.vp(v) == s.vp(v));
        lemma_vp_update(t, v, Vp { regs: msr_written(regs, info), ..s.vp(v) });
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
        | Exit::PortIo { .. }
        | Exit::Hlt
        | Exit::Deliverable
        | Exit::Yield => {
            lemma_to_root(pre, cpu, e, info);
        },
        Exit::Vmcall => {
            if v.partition == ROOT {
                let policy = pre.partitions[v.partition].policy;
                let regs = handled_effect(e, info, pre.vp(v).regs, cpuid_view(pre, v), policy);
                lemma_vp_update(pre, v, Vp { regs, ..pre.vp(v) });
            } else {
                lemma_to_root(pre, cpu, e, info);
            }
        },
        Exit::Msr { msr, write } => {
            if page_exit(v, e) {
                lemma_page_access(pre, v, msr, write, info);
            } else {
                let policy = pre.partitions[v.partition].policy;
                let regs = handled_effect(e, info, pre.vp(v).regs, cpuid_view(pre, v), policy);
                lemma_vp_update(pre, v, Vp { regs, ..pre.vp(v) });
            }
        },
        _ => {
            let policy = pre.partitions[v.partition].policy;
            let regs = handled_effect(e, info, pre.vp(v).regs, cpuid_view(pre, v), policy);
            lemma_vp_update(pre, v, Vp { regs, ..pre.vp(v) });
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
