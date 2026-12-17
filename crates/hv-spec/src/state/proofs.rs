// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::invariant::*;

verus! {

/// On a platform that runs no stage B partition, every partition is stage A (`inv_stages`), so
/// the calls' stage B rules don't apply.
pub proof fn lemma_stage_a(s: State)
    requires
        inv(s),
        !s.platform.apic,
    ensures
        forall|p: PartitionId| #[trigger] s.partitions.contains_key(p) ==> !s.partitions[p].apic,
{
}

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

/// The hidden functions' ECAM pages are their DeviceIDs past the frame of the ECAM window's base.
pub proof fn lemma_hidden_pages(platform: Platform)
    ensures
        forall|f: Frame| #[trigger]
            hidden_pages(platform).contains(f) <==> (platform.ecam matches Some(e) && exists|k: int|

                0 <= k < platform.root_intercepts.hidden.len() && f == e
                    + #[trigger] platform.root_intercepts.hidden[k]),
{
    if let Some(e) = platform.ecam {
        let hidden = platform.root_intercepts.hidden;
        let pages = ecam_pages(e, hidden);
        pages.to_set_ensures();
        assert forall|f: Frame| #[trigger] hidden_pages(platform).contains(f) implies exists|k: int|

            0 <= k < hidden.len() && f == e + #[trigger] hidden[k] by {
            let k = choose|k: int| 0 <= k < pages.len() && pages[k] == f;
            assert(f == e + hidden[k]);
        }
        assert forall|f: Frame, k: int|
            0 <= k < hidden.len() && f == e + #[trigger] hidden[k] implies #[trigger] hidden_pages(
            platform,
        ).contains(f) by {
            assert(pages[k] == f);
        }
    }
}

/// Without the frame of all ones, the root's space and identity domain are the identity maps over
/// the frames that the root may access.
pub proof fn lemma_root_space_plain(frames: Map<Frame, FrameState>, platform: Platform)
    requires
        platform.ones is None,
    ensures
        root_space(frames, platform) == root_identity(frames, Perms::all()),
        root_domain(frames, platform) == root_identity(frames, Perms::dma()),
{
}

/// What the root's space maps page `g` to: itself, a frame that the root may access, with all
/// rights, or, at a hidden function's ECAM page, the frame of all ones, read-only.
pub proof fn lemma_root_space_frame(frames: Map<Frame, FrameState>, platform: Platform, g: Gfn)
    requires
        root_space(frames, platform).contains_key(g),
    ensures
        ({
            let m = root_space(frames, platform)[g];
            ||| {
                &&& m == (Mapping { frame: g, perms: Perms::all() })
                &&& frames.contains_key(g)
                &&& frames[g].root_accessible()
                &&& platform.ones != Some(g)
            }
            ||| {
                &&& platform.ones == Some(m.frame)
                &&& hidden_pages(platform).contains(g)
                &&& m.perms == Perms::read_only()
            }
        }),
{
}

/// A step that keeps which frames the root may access, and every reserved and hv frame, keeps
/// the root's space and identity domain, and what `inv_root` says of the frame of all ones and
/// of the hidden functions' ECAM pages.
pub proof fn lemma_root_kept(s: State, frames: Map<Frame, FrameState>)
    requires
        inv_root(s),
        frames.dom() == s.frames.dom(),
        forall|f: Frame| #[trigger]
            s.frames.contains_key(f) ==> s.frames[f].root_accessible()
                == frames[f].root_accessible(),
        forall|f: Frame| #[trigger]
            s.frames.contains_key(f) && (s.frames[f] is Reserved || s.frames[f] is Hv) ==> frames[f]
                == s.frames[f],
    ensures
        root_space(frames, s.platform) == root_space(s.frames, s.platform),
        root_domain(frames, s.platform) == root_domain(s.frames, s.platform),
        s.platform.ones matches Some(o) ==> frames.contains_key(o) && frames[o] is Reserved,
        forall|f: Frame| #[trigger]
            hidden_pages(s.platform).contains(f) ==> frames.contains_key(f) && frames[f] is Hv,
{
    lemma_root_identity_eq(s.frames, frames, Perms::all());
    lemma_root_identity_eq(s.frames, frames, Perms::dma());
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
    lemma_root_kept(s, frames);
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

/// Pending events keep permitted sources when every VP keeps its events, and the devices and
/// their domains stay. Like `lemma_run_pages_kept`, the proof names each event in `s`, so that
/// the solver can apply `s`'s invariant.
pub proof fn lemma_events_kept(s: State, t: State)
    requires
        inv(s),
        t.devices == s.devices,
        t.domains == s.domains,
        forall|v: VpRef|
            #![trigger t.vp(v)]
            t.has_vp(v) ==> s.has_vp(v) && t.vp(v).events == s.vp(v).events,
    ensures
        forall|v: VpRef, e: Event|
            t.has_vp(v) && #[trigger] t.vp(v).events.contains(e) ==> t.permitted_source(
                v,
                e.source,
            ),
{
    assert forall|v: VpRef, e: Event|
        t.has_vp(v) && #[trigger] t.vp(v).events.contains(e) implies t.permitted_source(
        v,
        e.source,
    ) by {
        assert(s.vp(v).events.contains(e));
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
/// run page, preserves the invariant, as long as its pending events keep permitted sources, and its
/// PIC events are the ones that it had, or one alone (`pic_from`).
pub proof fn lemma_vp_update(s: State, v: VpRef, vp: Vp)
    requires
        inv(s),
        s.has_vp(v),
        vp.run == s.vp(v).run,
        vp.run_page == s.vp(v).run_page,
        forall|e: Event| #[trigger] vp.events.contains(e) ==> s.permitted_source(v, e.source),
        pic_from(s.vp(v).events, vp.events),
    ensures
        inv(s.with_vp(v, vp)),
{
    let t = s.with_vp(v, vp);
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.partitions[v.partition].vps.dom() =~= s.partitions[v.partition].vps.dom());
    lemma_shared_kept(s, t);
    lemma_run_pages_kept(s, t);
    // Every VP keeps its run state, and every VP but `v` all of its state.
    assert forall|w: VpRef| #![trigger t.vp(w)] t.has_vp(w) implies {
        &&& s.has_vp(w)
        &&& t.vp(w).run == s.vp(w).run
        &&& w != v ==> t.vp(w) == s.vp(w)
    } by {}
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_kept(s, t);
    }
    assert(t.aspace(ROOT) == s.aspace(ROOT));
    assert(inv_vps(t));
    // Every partition keeps its large pages and its address space.
    assert forall|p: PartitionId, b: Gfn|
        t.is_child(p) && #[trigger] t.partitions[p].large.contains(b) implies large_mapped(
        t.aspace(p),
        b,
    ) by {
        assert(s.partitions[p].large.contains(b));
        assert(t.aspace(p) == s.aspace(p));
    }
    assert forall|w: VpRef, e: Event|
        t.has_vp(w) && #[trigger] t.vp(w).events.contains(e) implies t.permitted_source(
        w,
        e.source,
    ) by {
        if w != v {
            assert(s.vp(w).events.contains(e));
        }
    }
    assert(inv_interrupts(t));
}

} // verus!
