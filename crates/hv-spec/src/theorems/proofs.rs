// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::invariant::*;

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
    let ident = root_identity(s.frames, Perms::all());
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
    assert(ident.contains_key(g) && ident[g].frame == g);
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

} // verus!
