// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::invariant::*;
use crate::state::proofs::lemma_root_space_frame;

pub mod t6;

verus! {

/// A frame that a child reaches is shared with that child.
proof fn lemma_child_reaches_shared(s: State, p: PartitionId, f: Frame)
    requires
        inv(s),
        s.is_child(p),
        s.reaches(p, f),
    ensures
        s.frames.contains_key(f),
        s.frames[f] == (FrameState::Shared { child: p }),
{
    if s.cpu_reaches(p, f) {
        let g = choose|g: Gfn| #[trigger] s.aspace(p).contains_key(g) && s.aspace(p)[g].frame == f;
        assert(s.aspace(p)[g].frame == f);
    } else {
        let (d, g) = choose|d: DomainId, g: Gfn|
            #![trigger s.domains[d].map.contains_key(g)]
            {
                &&& s.domains.contains_key(d)
                &&& s.domains[d].owner == p
                &&& s.domains[d].map.contains_key(g)
                &&& s.domains[d].map[g].frame == f
            };
        assert(s.domains[d].map[g].frame == f);
        assert(s.aspace(p)[g].frame == f);
    }
}

/// A frame that the root reaches is one it may access.
proof fn lemma_root_reaches_accessible(s: State, f: Frame)
    requires
        inv(s),
        s.reaches(ROOT, f),
    ensures
        s.frames.contains_key(f),
        s.frames[f].root_accessible(),
{
    let g = if s.cpu_reaches(ROOT, f) {
        choose|g: Gfn| #[trigger] s.aspace(ROOT).contains_key(g) && s.aspace(ROOT)[g].frame == f
    } else {
        let (d, g) = choose|d: DomainId, g: Gfn|
            #![trigger s.domains[d].map.contains_key(g)]
            {
                &&& s.domains.contains_key(d)
                &&& s.domains[d].owner == ROOT
                &&& s.domains[d].map.contains_key(g)
                &&& s.domains[d].map[g].frame == f
            };
        assert(s.domains[d].map[g].frame == f);
        g
    };
    lemma_root_space_frame(s.frames, s.platform, g);
}

pub proof fn lemma_inv_t1(s: State)
    requires
        inv(s),
    ensures
        t1_child_memory_isolation(s),
{
    assert forall|p: PartitionId, q: PartitionId, f: Frame|
        #![trigger s.reaches(p, f), s.reaches(q, f)]
        s.is_child(p) && s.is_child(q) && p != q && s.reaches(p, f) implies !s.reaches(q, f) by {
        lemma_child_reaches_shared(s, p, f);
        if s.reaches(q, f) {
            lemma_child_reaches_shared(s, q, f);
        }
    }
}

pub proof fn lemma_inv_t2(s: State)
    requires
        inv(s),
    ensures
        t2_hv_integrity(s),
{
    assert forall|p: PartitionId, g: Gfn|
        #![trigger s.aspace(p)[g]]
        s.partitions.contains_key(p) && s.aspace(p).contains_key(g) implies !s.hv_owned(
        s.aspace(p)[g].frame,
    ) by {
        let f = s.aspace(p)[g].frame;
        assert(s.reaches(p, f));
        if p == ROOT {
            lemma_root_reaches_accessible(s, f);
        } else {
            lemma_child_reaches_shared(s, p, f);
        }
    }
    assert forall|d: DomainId, g: Gfn|
        #![trigger s.domains[d].map[g]]
        s.domains.contains_key(d) && s.domains[d].map.contains_key(g) implies !s.hv_owned(
        s.domains[d].map[g].frame,
    ) by {
        let p = s.domains[d].owner;
        let f = s.domains[d].map[g].frame;
        assert(s.dma_reaches(p, f));
        if p == ROOT {
            lemma_root_reaches_accessible(s, f);
        } else {
            lemma_child_reaches_shared(s, p, f);
        }
    }
}

pub proof fn lemma_inv_t3(s: State)
    requires
        inv(s),
    ensures
        t3_root_confinement(s),
{
    assert forall|g: Gfn| #[trigger] s.aspace(ROOT).contains_key(g) implies root_may_reach(
        s,
        s.aspace(ROOT)[g].frame,
    ) by {
        let f = s.aspace(ROOT)[g].frame;
        assert(s.cpu_reaches(ROOT, f));
        lemma_root_reaches_accessible(s, f);
    }
    assert forall|d: DomainId, g: Gfn|
        #![trigger s.domains[d].map.contains_key(g)]
        s.domains.contains_key(d) && s.domains[d].owner == ROOT && s.domains[d].map.contains_key(
            g,
        ) implies root_may_reach(s, s.domains[d].map[g].frame) by {
        let f = s.domains[d].map[g].frame;
        assert(s.dma_reaches(ROOT, f));
        lemma_root_reaches_accessible(s, f);
    }
    assert forall|f: Frame| #[trigger] hidden_pages(s.platform).contains(f) implies {
        &&& s.frames.contains_key(f)
        &&& s.frames[f] is Hv
        &&& s.aspace(ROOT).contains_key(f) ==> (s.platform.ones matches Some(o) && s.aspace(ROOT)[f]
            == (Mapping { frame: o, perms: Perms::read_only() }))
    } by {
        if s.aspace(ROOT).contains_key(f) {
            lemma_root_space_frame(s.frames, s.platform, f);
        }
    }
}

pub proof fn lemma_inv_t4(s: State)
    requires
        inv(s),
    ensures
        t4_tlb_safety(s),
{
}

pub proof fn lemma_inv_t5(s: State)
    requires
        inv(s),
    ensures
        t5_interrupt_isolation(s),
{
}

pub proof fn lemma_inv_t10(s: State)
    requires
        inv(s),
    ensures
        t10_child_confinement(s),
{
    assert forall|p: PartitionId, f: Frame| #[trigger]
        s.reaches(p, f) && s.is_child(p) implies s.frames.contains_key(f) && s.frames[f] == (
    FrameState::Shared { child: p }) by {
        lemma_child_reaches_shared(s, p, f);
    }
}

/// Every step follows T4's reuse rule: only CreatePartition adds a partition, with an identifier
/// that no partition holds, and the invariant keeps the CPUs' caches to live partitions.
pub proof fn lemma_next_t4_tag_reuse(pre: State, post: State, step: Step)
    requires
        inv(pre),
        next(pre, post, step),
    ensures
        t4_tag_reuse(pre, post),
{
    if let Step::Hypercall { cpu, call, outcome, len } = step {
        crate::hypercall::proofs::lemma_hypercall(pre, post, cpu, call, outcome, len);
    } else {
        assert(post.partitions.dom() <= pre.partitions.dom());
    }
}

/// If hv refines the model (`refines`), every state that it reaches satisfies the invariant, and
/// so T1–T5 and T10.
pub proof fn lemma_end_to_end<C>(
    start: spec_fn(C) -> bool,
    step: spec_fn(C, C) -> bool,
    abs: spec_fn(C) -> State,
    c: C,
)
    requires
        refines(start, step, abs),
        reachable(start, step, c),
    ensures
        inv(abs(c)),
        t1_child_memory_isolation(abs(c)),
        t2_hv_integrity(abs(c)),
        t3_root_confinement(abs(c)),
        t4_tlb_safety(abs(c)),
        t5_interrupt_isolation(abs(c)),
        t10_child_confinement(abs(c)),
{
    let trace = choose|trace: Seq<C>| #[trigger]
        trace_from(start, step, trace) && trace.last() == c;
    lemma_trace_inv(start, step, abs, trace, trace.len() - 1);
    lemma_inv_t1(abs(c));
    lemma_inv_t2(abs(c));
    lemma_inv_t3(abs(c));
    lemma_inv_t4(abs(c));
    lemma_inv_t5(abs(c));
    lemma_inv_t10(abs(c));
}

/// Every state of a trace of a system that refines the model abstracts to a state that satisfies
/// the invariant.
proof fn lemma_trace_inv<C>(
    start: spec_fn(C) -> bool,
    step: spec_fn(C, C) -> bool,
    abs: spec_fn(C) -> State,
    trace: Seq<C>,
    i: int,
)
    requires
        refines(start, step, abs),
        trace_from(start, step, trace),
        0 <= i < trace.len(),
    ensures
        inv(abs(trace[i])),
    decreases i,
{
    if i == 0 {
        crate::system::proofs::lemma_init(abs(trace[0]));
    } else {
        lemma_trace_inv(start, step, abs, trace, i - 1);
        assert(step(trace[i - 1], trace[i]));
        let (steps, t) = choose|steps: Seq<Step>, t: State| #[trigger]
            runs(abs(trace[i - 1]), steps, t) && caches_settle(t, abs(trace[i]));
        crate::system::proofs::lemma_runs_inv(abs(trace[i - 1]), steps, t);
        crate::env::proofs::lemma_caches_settle_inv(t, abs(trace[i]));
    }
}

} // verus!
