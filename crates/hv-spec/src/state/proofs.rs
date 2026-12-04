// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::invariant::*;

verus! {

/// The root's identity map depends only on which frames the root may access.
pub proof fn lemma_root_identity_eq(
    a: Map<Frame, FrameState>,
    b: Map<Frame, FrameState>,
    perms: Perms,
)
    requires
        a.dom() == b.dom(),
        forall|f: Frame| #[trigger]
            a.contains_key(f) ==> a[f].root_accessible() == b[f].root_accessible(),
    ensures
        root_identity(a, perms) == root_identity(b, perms),
{
    assert(a.dom().filter(|f: Frame| a[f].root_accessible()) =~= b.dom().filter(
        |f: Frame| b[f].root_accessible(),
    ));
    assert(root_identity(a, perms) =~= root_identity(b, perms));
}

/// Changing only the CPUs' caches and flushed generations preserves the invariant, as long as
/// no flushed generation passes the last one issued, the CPUs cache translations only of live
/// partitions, and every stale translation stays on a CPU that doesn't run its partition and has
/// to flush it.
pub proof fn lemma_cpus_update(s: State, cpus: Map<CpuId, Cpu>)
    requires
        inv(s),
        cpus.dom() == s.cpus.dom(),
        forall|c: CpuId| #[trigger] cpus.contains_key(c) ==> cpus[c].mode == s.cpus[c].mode,
        forall|c: CpuId, p: PartitionId|
            cpus.contains_key(c) ==> #[trigger] cpus[c].flushed_gen(p) <= s.last_gen,
        forall|c: CpuId, e: TlbEntry|
            cpus.contains_key(c) && #[trigger] cpus[c].tlb.contains(e)
                ==> s.partitions.contains_key(e.partition),
        forall|c: CpuId, e: TlbEntry|
            cpus.contains_key(c) && #[trigger] cpus[c].tlb.contains(e) && !s.tlb_current(e) ==> {
                &&& s.running(c).partition != e.partition
                &&& s.partitions.contains_key(e.partition) ==> cpus[c].flushed_gen(e.partition)
                    < s.partitions[e.partition].ept_gen
            },
    ensures
        inv(State { cpus, ..s }),
{
    let t = State { cpus, ..s };
    // Only these clauses read the CPUs; the others hold as in `s`.
    assert(inv_platform(t));
    assert(inv_root(t));
    assert(inv_vps(t));
    assert(inv_tlbs(t));
}

/// Changing only the users of pool frames preserves the invariant, as long as every frame
/// changed stays in the pool, for no user or for a live one.
pub proof fn lemma_pool_update(s: State, frames: Map<Frame, FrameState>)
    requires
        inv(s),
        frames.dom() == s.frames.dom(),
        forall|f: Frame| #[trigger]
            frames.contains_key(f) && frames[f] != s.frames[f] ==> {
                &&& s.frames[f] is HvPool
                &&& match frames[f] {
                    FrameState::HvPool { user: Some(p) } => s.partitions.contains_key(p),
                    FrameState::HvPool { user: None } => true,
                    _ => false,
                }
            },
    ensures
        inv(State { frames, ..s }),
{
    lemma_root_identity_eq(s.frames, frames, Perms::all());
    lemma_root_identity_eq(s.frames, frames, Perms::dma());
}

/// The VP that a CPU runs exists and is running there.
pub proof fn lemma_running(s: State, c: CpuId)
    requires
        inv(s),
        s.cpus.contains_key(c),
    ensures
        s.has_vp(s.running(c)),
        s.vp(s.running(c)).run == (RunState::Running { cpu: c }),
{
    match s.cpus[c].mode {
        CpuMode::Root => {
            // The root has one VP per CPU, running on that CPU (`inv_root`).
            assert(s.partitions[ROOT].vps.dom().contains(c));
        },
        CpuMode::Child { vp, .. } => {
            // A CPU runs a child VP only while that VP runs on it (`inv_vps`).
            assert(s.has_vp(vp) && s.vp(vp).run == (RunState::Running { cpu: c }));
        },
    }
}

/// Shared frames stay mapped by their child when neither their state nor that child's address
/// space changes.
pub proof fn lemma_shared_kept(s: State, t: State)
    requires
        inv(s),
        forall|f: Frame| #[trigger]
            t.frames.contains_key(f) && t.frames[f] is Shared ==> {
                &&& s.frames.contains_key(f)
                &&& s.frames[f] == t.frames[f]
                &&& t.aspace(t.frames[f]->child) == s.aspace(t.frames[f]->child)
            },
    ensures
        forall|f: Frame| #[trigger]
            t.frames.contains_key(f) && t.frames[f] is Shared ==> t.cpu_reaches(
                t.frames[f]->child,
                f,
            ),
{
    assert forall|f: Frame| #[trigger]
        t.frames.contains_key(f) && t.frames[f] is Shared implies t.cpu_reaches(
        t.frames[f]->child,
        f,
    ) by {
        let child = s.frames[f]->child;
        let g = choose|g: Gfn| #[trigger]
            s.aspace(child).contains_key(g) && s.aspace(child)[g].frame == f;
        assert(t.aspace(child).contains_key(g) && t.aspace(child)[g].frame == f);
    }
}

/// Run pages stay root-owned RAM when root-owned frames stay so and every VP keeps its run page.
/// The proof names each run page in `s`, so that the solver can apply `s`'s invariant. Left to
/// find that term on its own, it fails in some contexts, such as with vstd's `alloc` feature on.
pub proof fn lemma_run_pages_kept(s: State, t: State)
    requires
        inv(s),
        forall|f: Frame| #[trigger]
            s.frames.contains_key(f) && s.frames[f] is Root ==> t.frames.contains_key(f)
                && t.frames[f] is Root,
        forall|v: VpRef|
            #![trigger t.vp(v)]
            t.has_vp(v) ==> s.has_vp(v) && t.vp(v).run_page == s.vp(v).run_page,
    ensures
        forall|v: VpRef, f: Frame|
            t.has_vp(v) && #[trigger] t.vp(v).run_page.contains(f) ==> t.frames.contains_key(f)
                && t.frames[f] is Root,
{
    assert forall|v: VpRef, f: Frame|
        t.has_vp(v) && #[trigger] t.vp(v).run_page.contains(f) implies t.frames.contains_key(f)
        && t.frames[f] is Root by {
        assert(s.vp(v).run_page.contains(f));
    }
}

/// Run pages stay root-owned RAM when every VP keeps its run page and the frames in run pages
/// keep their states, as when a call changes only frames outside them. Like
/// `lemma_run_pages_kept`, the proof names each run page in `s`.
pub proof fn lemma_run_pages_outside(s: State, t: State)
    requires
        inv(s),
        forall|f: Frame| #[trigger]
            s.in_run_page(f) ==> t.frames.contains_key(f) && t.frames[f] == s.frames[f],
        forall|v: VpRef|
            #![trigger t.vp(v)]
            t.has_vp(v) ==> s.has_vp(v) && t.vp(v).run_page == s.vp(v).run_page,
    ensures
        forall|v: VpRef, f: Frame|
            t.has_vp(v) && #[trigger] t.vp(v).run_page.contains(f) ==> t.frames.contains_key(f)
                && t.frames[f] is Root,
{
    assert forall|v: VpRef, f: Frame|
        t.has_vp(v) && #[trigger] t.vp(v).run_page.contains(f) implies t.frames.contains_key(f)
        && t.frames[f] is Root by {
        assert(s.vp(v).run_page.contains(f));
        assert(s.in_run_page(f));
    }
}

/// Changing a VP's registers, activity, pending events, or CPUID table, but not its run state or
/// run page, preserves the invariant, as long as its pending events keep permitted sources.
pub proof fn lemma_vp_update(s: State, v: VpRef, vp: Vp)
    requires
        inv(s),
        s.has_vp(v),
        vp.run == s.vp(v).run,
        vp.run_page == s.vp(v).run_page,
        forall|e: Event| #[trigger] vp.events.contains(e) ==> s.permitted_source(v, e.source),
    ensures
        inv(s.with_vp(v, vp)),
{
    let t = s.with_vp(v, vp);
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.partitions[v.partition].vps.dom() =~= s.partitions[v.partition].vps.dom());
    lemma_shared_kept(s, t);
    lemma_run_pages_kept(s, t);
}

} // verus!
