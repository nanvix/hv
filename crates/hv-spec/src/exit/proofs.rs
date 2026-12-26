// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::hypercall::status;
use hv_hwspec::lapic::access::{Apic, write_allows};
use hv_hwspec::lapic::local::error_allows;
use hv_hwspec::lapic::regs::{x2apic_reg, xapic_reg};

use super::flush::*;
use super::*;
use crate::abi::apic::{VERSION, apic_of, base, count, deadline, irr, pending, vlapic_events};
use crate::invariant::*;
use crate::state::proofs::*;

verus! {

/// A stage B APIC access cannot also take a generic MSR or CR8 step, regardless of the MSR policy.
pub proof fn lemma_apic_exclusive(
    pre: State,
    post: State,
    cpu: CpuId,
    msr: nat,
    write: bool,
    tsc: nat,
    info: ExitInfo,
)
    requires
        pre.partitions[pre.running(cpu).partition].apic,
    ensures
        apic_msr(msr) ==> !exit(pre, post, cpu, Exit::Msr { msr, write, tsc }, info),
        apic_msr(msr) ==> !exit(pre, post, cpu, Exit::UnknownMsr { msr }, info),
        !exit(pre, post, cpu, Exit::CrAccess { cr: 8 }, info),
{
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
    assert forall|p: PartitionId| #![trigger t.partitions[p]] t.is_child(p) implies {
        &&& s.is_child(p)
        &&& t.partitions[p].aspace == s.partitions[p].aspace
        &&& t.partitions[p].large == s.partitions[p].large
        &&& t.partitions[p].policy == s.partitions[p].policy
    } by {}
    crate::hypercall::memory::proofs::lemma_children_kept(s, t);
    // Every VP keeps its run page; the child VP stops, and the root's keeps running. Every VP but
    // `v` and `r` keeps all of its state, as every CPU but `cpu` does.
    assert forall|w: VpRef| #![trigger t.vp(w)] t.has_vp(w) implies {
        &&& s.has_vp(w)
        &&& t.vp(w).run_page == s.vp(w).run_page
        &&& w == v ==> t.vp(w).run is Idle
        &&& w != v ==> t.vp(w).run == s.vp(w).run
        &&& w != v && w != r ==> t.vp(w) == s.vp(w)
    } by {}
    assert forall|c: CpuId| #[trigger] t.cpus.contains_key(c) && c != cpu implies t.cpus[c]
        == s.cpus[c] by {}
    lemma_run_pages_kept(s, t);
    // Every partition keeps its large pages and its address space.
    assert forall|p: PartitionId, b: Gfn|
        t.is_child(p) && #[trigger] t.partitions[p].large.contains(b) implies large_mapped(
        t.aspace(p),
        b,
    ) by {
        assert(s.partitions[p].large.contains(b));
        assert(t.aspace(p) == s.aspace(p));
    }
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
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_kept(s, t);
    }
}

/// A stage B VP's stop as `vp` preserves the invariant, as `lemma_to_root`'s return does: the VP
/// becomes idle, with its own events, and the CPU enters the root only after it flushes the
/// root's stale translations.
proof fn lemma_halt_stop(s: State, cpu: CpuId, vp: Vp, root: Regs)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        vp.events == s.vp(s.running(cpu)).events,
        vp.run_page == s.vp(s.running(cpu)).run_page,
    ensures
        inv(halt_stop(s, cpu, vp, root)),
{
    let v = s.running(cpu);
    let t = halt_stop(s, cpu, vp, root);
    lemma_running(s, cpu);
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.partitions[v.partition].vps.dom() =~= s.partitions[v.partition].vps.dom());
    assert(t.partitions[ROOT].vps.dom() =~= s.partitions[ROOT].vps.dom());
    assert(t.cpus.dom() =~= s.cpus.dom());
    assert(t.frames == s.frames);
    lemma_shared_kept(s, t);
    assert forall|p: PartitionId| #![trigger t.partitions[p]] t.is_child(p) implies {
        &&& s.is_child(p)
        &&& t.partitions[p].aspace == s.partitions[p].aspace
        &&& t.partitions[p].large == s.partitions[p].large
        &&& t.partitions[p].policy == s.partitions[p].policy
    } by {}
    crate::hypercall::memory::proofs::lemma_children_kept(s, t);
    // Every VP keeps its run page; the stopped VP is idle, and every other VP keeps its run state.
    assert forall|w: VpRef| #![trigger t.vp(w)] t.has_vp(w) implies {
        &&& s.has_vp(w)
        &&& t.vp(w).run_page == s.vp(w).run_page
        &&& w == v ==> t.vp(w).run is Idle
        &&& w != v ==> t.vp(w).run == s.vp(w).run
    } by {}
    lemma_run_pages_kept(s, t);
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
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_kept(s, t);
    }
}

/// Stage B's HLT preserves the invariant: the VP is halted past its HLT, and either stays on its
/// CPU or returns to the root (`lemma_halt_stop`).
proof fn lemma_stage_b_hlt(s: State, cpu: CpuId, decision: Halt, info: ExitInfo)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
    ensures
        inv(after_halt(s, cpu, decision, info)),
{
    let v = s.running(cpu);
    let h = hlt_vp(s, cpu, info);
    lemma_running(s, cpu);
    let root = s.vp(VpRef { partition: ROOT, index: cpu }).regs;
    let len = s.cpus[cpu].mode->vmcall_len;
    match decision {
        Halt::Interrupt => lemma_halt_stop(
            s,
            cpu,
            h,
            dispatch_return(root, v, Exit::Yield, info, h.regs, len),
        ),
        Halt::Wake => lemma_vp_update(s, v, Vp { activity: Activity::Active, ..h }),
        Halt::Window => lemma_halt_stop(
            s,
            cpu,
            h,
            dispatch_return(root, v, Exit::Deliverable, info, h.regs, len),
        ),
        Halt::Sleep => lemma_halt_stop(s, cpu, h, halted_return(root, len)),
    }
}

/// A stage B VP's vLAPIC access preserves the invariant: only the VP changes, and the events that a
/// write adds come from the VP itself, or an EOI broadcast, which leaves the events as they are,
/// returns to the root (`lemma_halt_stop`).
proof fn lemma_apic(
    s: State,
    cpu: CpuId,
    e: Exit,
    access: ApicAccess,
    result: ApicResult,
    info: ExitInfo,
)
    requires
        inv(s),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
    ensures
        inv(apic_served(s, cpu, e, access, result, info)),
{
    let v = s.running(cpu);
    let vp = s.vp(v);
    lemma_running(s, cpu);
    let after = Vp {
        regs: apic_regs(vp.regs, access, result, info),
        events: apic_events(vp.events, result, v),
        ..vp
    };
    if eoi_broadcast(result) {
        let root = s.vp(VpRef { partition: ROOT, index: cpu }).regs;
        let len = s.cpus[cpu].mode->vmcall_len;
        lemma_halt_stop(s, cpu, after, dispatch_return(root, v, e, info, after.regs, len));
    } else {
        assert forall|ev: Event| #[trigger] after.events.contains(ev) implies s.permitted_source(
            v,
            ev.source,
        ) && (ev.source is Pic ==> vp.events.contains(ev)) by {
            if !vp.events.contains(ev) {
                // Only `written_events` adds events, each from the VP itself.
                assert(ev == Event { source: IrqSource::Vp { from: v }, vector: ev.vector });
            }
        }
        lemma_vp_update(s, v, after);
    }
}

/// The IRR that a vLAPIC write's events hold (`written_events`) is the one that the write leaves in
/// `a`, whose IRR, as every APIC's, holds no vector below 16 (`lapic::receive_fixed`), which
/// `abi::apic::irr` leaves out.
pub proof fn lemma_written_irr(events: Set<Event>, a: Apic, v: VpRef)
    requires
        a.ints.irr.len() == 256,
        forall|w: int| 0 <= w < 16 ==> !#[trigger] a.ints.irr[w],
    ensures
        irr(written_events(events, a, v)) == a.ints.irr,
{
    let after = written_events(events, a, v);
    assert forall|w: int| 0 <= w < 256 implies #[trigger] irr(after)[w] == a.ints.irr[w] by {
        let n = w as nat;
        if 16 <= w && a.ints.irr[w] && irr(events)[w] {
            // The vLAPIC's events of the vector stay.
            let e = choose|e: Event| #[trigger] vlapic_events(events).contains(e) && e.vector == n;
            assert(vlapic_events(after).contains(e));
        } else if 16 <= w && a.ints.irr[w] {
            // The vector is new, and pends from the VP itself.
            assert(Set::<nat>::range(16, 256).contains(n));
            assert(vlapic_events(after).contains(
                Event { source: IrqSource::Vp { from: v }, vector: n },
            ));
        } else if 16 <= w && pending(vlapic_events(after), n) {
            let e = choose|e: Event| #[trigger] vlapic_events(after).contains(e) && e.vector == n;
            assert(after.contains(e));
        }
    }
    assert(irr(after) =~= a.ints.irr);
}

/// An EOI broadcast leaves the VP's events as its write would (`written_events`), so `apic_events`
/// keeps them: only an EOI broadcasts, and it clears an ISR bit but no IRR bit (`lapic::eoi`), and
/// records no error, so it raises no error interrupt (`local::error_allows`).
pub proof fn lemma_eoi_events(
    vp: Vp,
    v: VpRef,
    now: nat,
    maxphyaddr: nat,
    access: ApicAccess,
    operand: u64,
    result: ApicResult,
)
    requires
        apic_allows(
            apic_of(vp),
            base(vp.regs),
            deadline(vp.regs),
            count(vp.regs),
            now,
            maxphyaddr,
            access,
            operand,
            result,
        ),
        eoi_broadcast(result),
    ensures
        written_events(vp.events, result->apic, v) == vp.events,
{
    let a = apic_of(vp);
    let b = result->apic;
    match access {
        ApicAccess::Write { msr } => {
            let r = x2apic_reg(VERSION, msr as u32)->0;
            let mid = choose|mid: Apic| #[trigger]
                write_allows(a, mid, r, true, operand, result->effect) && error_allows(
                    a.ints.errors,
                    mid,
                    b,
                );
            assert(r is Eoi);
            assert(hv_hwspec::lapic::eoi(a.ints).0.irr == a.ints.irr);
            assert(b == mid);
            assert(b.ints.irr == irr(vp.events));
        },
        ApicAccess::Page { index, .. } => {
            let r = xapic_reg(VERSION, index as u64)->0;
            let mid = choose|mid: Apic| #[trigger]
                write_allows(a, mid, r, false, operand, result->effect) && error_allows(
                    a.ints.errors,
                    mid,
                    b,
                );
            assert(r is Eoi);
            assert(hv_hwspec::lapic::eoi(a.ints).0.irr == a.ints.irr);
            assert(b == mid);
            assert(b.ints.irr == irr(vp.events));
        },
        _ => {},
    }
    let after = written_events(vp.events, b, v);
    assert forall|e: Event| #[trigger] after.contains(e) == vp.events.contains(e) by {
        if vp.events.contains(e) && !(e.source is Pic) {
            assert(vlapic_events(vp.events).contains(e));
        }
    }
    assert(after =~= vp.events);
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
            stale: part.stale,
            flushes: part.flushes,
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
    // The partition keeps its phase and its VPs, so the CPUs run the VPs that they ran.
    assert forall|w: VpRef| #![trigger t.vp(w)] t.has_vp(w) implies s.has_vp(w) && t.vp(w) == s.vp(
        w,
    ) by {}
    assert(inv_vps(t));
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_vps(s, t);
    }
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

/// `t` differs from `s` only in partition `q`'s marks, its waits, and its VPs' registers, as the
/// remote flush's steps leave it.
pub open spec fn flush_shaped(s: State, t: State, q: PartitionId) -> bool {
    let (part, next) = (s.partitions[q], t.partitions[q]);
    &&& t == s.with_partition(q, next)
    &&& next == (Partition { vps: next.vps, stale: next.stale, flushes: next.flushes, ..part })
    &&& next.vps.dom() == part.vps.dom()
    &&& forall|i: VpIndex| #[trigger]
        next.vps.contains_key(i) ==> next.vps[i] == (Vp { regs: next.vps[i].regs, ..part.vps[i] })
}

/// Clearing a VP's mark changes only its partition's marks and waits.
pub proof fn lemma_fresh_shape(s: State, v: VpRef)
    requires
        s.partitions.contains_key(v.partition),
    ensures
        flush_shaped(s, fresh(s, v), v.partition),
{
    let part = s.partitions[v.partition];
    if !part.stale.contains(v.index) {
        assert(s.partitions.insert(v.partition, part) =~= s.partitions);
    }
}

/// A call that hv handles itself changes only the VP's partition: its marks and waits, and the
/// VP's registers.
pub proof fn lemma_fast_call_shape(s: State, v: VpRef, call: ChildCall, info: ExitInfo)
    requires
        s.has_vp(v),
    ensures
        flush_shaped(s, fast_call(s, v, call, info), v.partition),
{
    let t = fast_call(s, v, call, info);
    match call {
        ChildCall::Flush { .. } => {},
        ChildCall::Failed { .. } => {
            assert(t.partitions[v.partition].vps.dom() =~= s.partitions[v.partition].vps.dom());
        },
    }
}

/// A remote flush's completion changes only the VP's partition: its waits and marks, and the VP's
/// registers.
pub proof fn lemma_flush_done_shape(s: State, v: VpRef, info: ExitInfo)
    requires
        s.has_vp(v),
        s.partitions[v.partition].flushes.contains_key(v.index),
    ensures
        flush_shaped(s, flush_done(s, v, info), v.partition),
{
    let q = v.partition;
    let part = s.partitions[q];
    let reps = part.flushes[v.index].reps;
    let t = s.with_partition(q, Partition { flushes: part.flushes.remove(v.index), ..part });
    let vp = Vp {
        regs: fast_return(s.vp(v).regs, status::SUCCESS.0 as nat, reps, info),
        ..s.vp(v)
    };
    let u = t.with_vp(v, vp);
    let w = flush_done(s, v, info);
    lemma_fresh_shape(u, v);
    assert(u.partitions[q].vps.dom() =~= part.vps.dom());
    assert(w.partitions =~= s.partitions.insert(q, w.partitions[q]));
    assert(w == s.with_partition(q, w.partitions[q]));
}

/// Clearing a VP's mark preserves the invariant, and changes only the marks and waits.
pub proof fn lemma_fresh(s: State, v: VpRef)
    requires
        inv(s),
        s.partitions.contains_key(v.partition),
    ensures
        inv(fresh(s, v)),
        flush_shaped(s, fresh(s, v), v.partition),
{
    lemma_fresh_shape(s, v);
    let part = s.partitions[v.partition];
    if part.stale.contains(v.index) {
        lemma_part_update(s, v.partition, fresh(s, v).partitions[v.partition]);
    }
}

/// A child's call that hv handles itself preserves the invariant: a flush changes only its
/// partition's marks and waits, and a refused call only the VP's registers.
proof fn lemma_fast_call(s: State, v: VpRef, call: ChildCall, info: ExitInfo)
    requires
        inv(s),
        s.has_vp(v),
    ensures
        inv(fast_call(s, v, call, info)),
{
    let part = s.partitions[v.partition];
    match call {
        ChildCall::Flush { targets, all, reps } => {
            let marked = reached(part, targets, all);
            lemma_part_update(
                s,
                v.partition,
                Partition {
                    stale: part.stale.union(marked),
                    flushes: part.flushes.insert(
                        v.index,
                        Flush { targets: marked.remove(v.index), reps },
                    ),
                    ..part
                },
            );
        },
        ChildCall::Failed { status, reps } => {
            lemma_vp_update(
                s,
                v,
                Vp { regs: fast_return(s.vp(v).regs, status, reps, info), ..s.vp(v) },
            );
        },
    }
}

/// A remote flush's completion preserves the invariant: it changes the partition's waits and
/// marks, and the VP's registers.
proof fn lemma_flush_done(s: State, v: VpRef, info: ExitInfo)
    requires
        inv(s),
        s.has_vp(v),
        s.partitions[v.partition].flushes.contains_key(v.index),
    ensures
        inv(flush_done(s, v, info)),
{
    let part = s.partitions[v.partition];
    let reps = part.flushes[v.index].reps;
    let t = s.with_partition(
        v.partition,
        Partition { flushes: part.flushes.remove(v.index), ..part },
    );
    lemma_part_update(s, v.partition, Partition { flushes: part.flushes.remove(v.index), ..part });
    assert(t.vp(v) == s.vp(v));
    let vp = Vp {
        regs: fast_return(s.vp(v).regs, status::SUCCESS.0 as nat, reps, info),
        ..s.vp(v)
    };
    lemma_vp_update(t, v, vp);
    lemma_fresh(t.with_vp(v, vp), v);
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
                    regs: init_state(
                        pre.vp(v).regs,
                        root_cpuid(cpu, 1, 0).0,
                        root_code_attributes(pre.platform.backend),
                    ),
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
                    regs: sipi_state(
                        pre.vp(v).regs,
                        vector,
                        root_code_attributes(pre.platform.backend),
                    ),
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
        | Exit::Yield
        | Exit::EntryRefused => {
            lemma_to_root(pre, cpu, e, info);
        },
        Exit::StageBHlt { decision } => {
            lemma_stage_b_hlt(pre, cpu, decision, info);
        },
        Exit::Apic { op: access, result, .. } => {
            lemma_apic(pre, cpu, e, access, result, info);
        },
        Exit::Vmcall => {
            if v.partition == ROOT {
                let policy = pre.partitions[v.partition].policy;
                let regs = handled_effect(
                    e,
                    info,
                    pre.vp(v).regs,
                    cpuid_view(pre, v),
                    policy,
                    pre.platform.backend,
                    v.partition == ROOT,
                );
                lemma_vp_update(pre, v, Vp { regs, ..pre.vp(v) });
            } else {
                lemma_to_root(pre, cpu, e, info);
            }
        },
        Exit::Msr { msr, write, tsc } => {
            if page_exit(v, e) {
                lemma_page_access(pre, v, msr, write, info);
            } else if time::time_exit(v, e) {
                time::proofs::lemma_time_access(pre, v, msr, write, tsc, info);
            } else {
                let policy = pre.partitions[v.partition].policy;
                let regs = handled_effect(
                    e,
                    info,
                    pre.vp(v).regs,
                    cpuid_view(pre, v),
                    policy,
                    pre.platform.backend,
                    v.partition == ROOT,
                );
                lemma_vp_update(pre, v, Vp { regs, ..pre.vp(v) });
            }
        },
        Exit::FastCall { input } => {
            lemma_fast_call(pre, v, child_call(pre.vp(v).regs, input), info);
        },
        Exit::FlushDone => {
            lemma_flush_done(pre, v, info);
        },
        _ => {
            let policy = pre.partitions[v.partition].policy;
            let regs = handled_effect(
                e,
                info,
                pre.vp(v).regs,
                cpuid_view(pre, v),
                policy,
                pre.platform.backend,
                v.partition == ROOT,
            );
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
        Vp {
            regs: taken_regs(pre.partitions[v.partition].apic, pre.vp(v), e),
            activity: Activity::Active,
            events: untaken(pre.vp(v).events, e),
            ..pre.vp(v)
        },
    );
}

/// In stage A, every event but the PIC's that outranks one above the VP's CR8 is above it too: CR8
/// holds fixed interrupts back by class, and a higher vector's class is no lower. So `inject`,
/// whose `first` orders the events whatever CR8 says of them, never leaves an event above CR8
/// waiting for one that CR8 holds back.
pub proof fn lemma_outranks_above_cr8(regs: Regs, f: Event, e: Event)
    requires
        outranks(f, e),
        !(f.source is Pic),
        above_cr8(regs, e),
    ensures
        above_cr8(regs, f),
{
    reveal(above_cr8);
}

/// A stage B VP's timer expiry preserves the invariant: only the VP changes, and the events that it
/// adds come from the VP itself.
pub proof fn lemma_expire(pre: State, post: State, vp: VpRef, apic: Apic, after: u64, left: Count)
    requires
        inv(pre),
        expire(pre, post, vp, apic, after, left),
    ensures
        inv(post),
{
    let (x, y) = (pre.vp(vp), expired(pre.vp(vp), vp, apic, after, left));
    assert forall|ev: Event| #[trigger] y.events.contains(ev) implies pre.permitted_source(
        vp,
        ev.source,
    ) && (ev.source is Pic ==> x.events.contains(ev)) by {
        if !x.events.contains(ev) {
            // Only `written_events` adds events, each from the VP itself.
            assert(ev == Event { source: IrqSource::Vp { from: vp }, vector: ev.vector });
        }
    }
    lemma_vp_update(pre, vp, y);
}

/// Putting an event back preserves the invariant: only the VP's registers and pending events
/// change, and the event's source is one that the VP may have.
pub proof fn lemma_untake(pre: State, post: State, cpu: CpuId, e: Event)
    requires
        inv(pre),
        untake(pre, post, cpu, e),
    ensures
        inv(post),
{
    let v = pre.running(cpu);
    lemma_running(pre, cpu);
    lemma_vp_update(
        pre,
        v,
        Vp {
            regs: untaken_regs(pre.partitions[v.partition].apic, pre.vp(v), e),
            events: pre.vp(v).events.insert(e),
            ..pre.vp(v)
        },
    );
}

} // verus!
