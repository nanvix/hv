// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::invariant::*;
use crate::state::proofs::*;

verus! {

pub proof fn lemma_deposit(s: State, f: Frame)
    requires
        inv(s),
        deposit_valid(s, f),
    ensures
        inv(deposit(s, f)),
{
    let t = deposit(s, f);
    assert(t.frames.dom() =~= s.frames.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.cpus.dom() =~= s.cpus.dom());
    assert(t.aspace(ROOT) =~= root_identity(t.frames, Perms::all()));
    assert(t.domains[ROOT_DOMAIN].map =~= root_identity(t.frames, Perms::dma()));
    lemma_shared_kept(s, t);
    lemma_children_kept(s, t);
    assert forall|c: CpuId, p: PartitionId|
        t.cpus.contains_key(c) implies #[trigger] t.cpus[c].flushed_gen(p) <= t.last_gen by {
        assert(s.cpus[c].flushed_gen(p) <= s.last_gen);
    }
}

pub proof fn lemma_withdraw(s: State, f: Frame)
    requires
        inv(s),
        withdraw_valid(s, f),
    ensures
        inv(withdraw(s, f)),
{
    let t = withdraw(s, f);
    assert(t.frames.dom() =~= s.frames.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.domains.dom() =~= s.domains.dom());
    assert(t.aspace(ROOT) =~= root_identity(t.frames, Perms::all()));
    assert(t.domains[ROOT_DOMAIN].map =~= root_identity(t.frames, Perms::dma()));
    lemma_shared_kept(s, t);
}

pub proof fn lemma_map(s: State, p: PartitionId, g: Gfn, f: Frame, perms: Perms)
    requires
        inv(s),
        map_valid(s, p, g, f, perms),
    ensures
        inv(map(s, p, g, f, perms)),
{
    let a = s.aspace(p);
    let t = map(s, p, g, f, perms);
    assert(t.frames.dom() =~= s.frames.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert forall|q: PartitionId, x: Gfn|
        #![trigger t.aspace(q)[x]]
        t.is_child(q) && t.aspace(q).contains_key(x) implies {
        &&& t.frames.contains_key(t.aspace(q)[x].frame)
        &&& t.frames[t.aspace(q)[x].frame] == (FrameState::Shared { child: q })
        &&& t.aspace(q)[x].perms.wf()
    } by {
        if !(q == p && x == g) {
            assert(s.aspace(q).contains_key(x) && s.aspace(q)[x] == t.aspace(q)[x]);
        }
    }
    lemma_root_identity_eq(s.frames, t.frames, Perms::all());
    lemma_root_identity_eq(s.frames, t.frames, Perms::dma());
    assert forall|h: Frame| #[trigger]
        t.frames.contains_key(h) && t.frames[h] is Shared implies t.cpu_reaches(
        t.frames[h]->child,
        h,
    ) by {
        if h == f {
            assert(t.aspace(p).contains_key(g) && t.aspace(p)[g].frame == f);
        } else {
            let child = s.frames[h]->child;
            let k = choose|k: Gfn| #[trigger]
                s.aspace(child).contains_key(k) && s.aspace(child)[k].frame == h;
            assert(t.aspace(child).contains_key(k) && t.aspace(child)[k].frame == h);
        }
    }
    // `g` isn't mapped, so it lies outside the child's large pages.
    assert forall|c: Gfn| #[trigger] t.partitions[p].large.contains(c) implies large_mapped(
        t.aspace(p),
        c,
    ) by {
        lemma_large(a, c);
        if in_page(c, g) {
            assert(a.contains_key(g));
        }
        lemma_large_kept(a, t.aspace(p), c);
    }
}

pub proof fn lemma_unmap(s: State, p: PartitionId, g: Gfn)
    requires
        inv(s),
        unmap_valid(s, p, g),
        !in_large(s, p, g),
    ensures
        inv(unmap(s, p, g)),
{
    let a = s.aspace(p);
    let t = unmap(s, p, g);
    lemma_outside_large(s, p, g);
    assert(t.frames.dom() =~= s.frames.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.cpus.dom() =~= s.cpus.dom());
    lemma_root_identity_eq(s.frames, t.frames, Perms::all());
    lemma_root_identity_eq(s.frames, t.frames, Perms::dma());
    assert forall|f: Frame| #[trigger]
        t.frames.contains_key(f) && t.frames[f] is Shared implies t.cpu_reaches(
        t.frames[f]->child,
        f,
    ) by {
        let child = s.frames[f]->child;
        let k = choose|k: Gfn| #[trigger]
            s.aspace(child).contains_key(k) && s.aspace(child)[k].frame == f;
        if child == p {
            assert(k != g);
        }
        assert(t.aspace(child).contains_key(k) && t.aspace(child)[k].frame == f);
    }
    assert forall|k: Gfn| #[trigger] t.aspace(p).contains_key(k) implies a[k].frame
        != a[g].frame by {
        assert(a[k] == s.aspace(p)[k]);
    }
    assert forall|q: PartitionId, x: Gfn|
        #![trigger t.aspace(q)[x]]
        t.is_child(q) && t.aspace(q).contains_key(x) implies {
        &&& t.frames.contains_key(t.aspace(q)[x].frame)
        &&& t.frames[t.aspace(q)[x].frame] == (FrameState::Shared { child: q })
        &&& t.aspace(q)[x].perms.wf()
    } by {
        assert(s.aspace(q).contains_key(x) && s.aspace(q)[x] == t.aspace(q)[x]);
        if q == p {
            assert(a[x].frame != a[g].frame);
        }
    }
    // `g` lies outside the child's large pages, which keep their translations.
    assert forall|c: Gfn| #[trigger] t.partitions[p].large.contains(c) implies large_mapped(
        t.aspace(p),
        c,
    ) by {
        lemma_large(a, c);
        lemma_large_kept(a, t.aspace(p), c);
    }
    assert(t.domains.dom() =~= s.domains.dom());
    assert forall|v: VpRef, e: Event|
        t.has_vp(v) && #[trigger] t.vp(v).events.contains(e) implies t.permitted_source(
        v,
        e.source,
    ) by {
        assert(s.vp(v).events.contains(e));
        if let IrqSource::Device { device } = e.source {
            assert(t.domains[t.devices[device]].owner == s.domains[s.devices[device]].owner);
        }
    }
    assert forall|c: CpuId, q: PartitionId|
        t.cpus.contains_key(c) implies #[trigger] t.cpus[c].flushed_gen(q) <= t.last_gen by {
        assert(s.cpus[c].flushed_gen(q) <= s.last_gen);
    }
}

pub proof fn lemma_protect(s: State, p: PartitionId, g: Gfn, perms: Perms)
    requires
        inv(s),
        unmap_valid(s, p, g),
        !in_large(s, p, g),
        perms.wf(),
    ensures
        inv(protect(s, p, g, perms)),
{
    let a = s.aspace(p);
    let t = protect(s, p, g, perms);
    lemma_outside_large(s, p, g);
    assert forall|q: PartitionId, x: Gfn|
        #![trigger t.aspace(q)[x]]
        t.is_child(q) && t.aspace(q).contains_key(x) implies {
        &&& t.frames.contains_key(t.aspace(q)[x].frame)
        &&& t.frames[t.aspace(q)[x].frame] == (FrameState::Shared { child: q })
        &&& t.aspace(q)[x].perms.wf()
    } by {
        assert(s.aspace(q).contains_key(x));
        if q == p && x == g {
            assert(a[g].frame == t.aspace(p)[g].frame);
        } else {
            assert(s.aspace(q)[x] == t.aspace(q)[x]);
        }
    }
    // `g` lies outside the child's large pages, which keep their translations.
    assert forall|c: Gfn| #[trigger] t.partitions[p].large.contains(c) implies large_mapped(
        t.aspace(p),
        c,
    ) by {
        lemma_large(a, c);
        lemma_large_kept(a, t.aspace(p), c);
    }
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.cpus.dom() =~= s.cpus.dom());
    assert forall|f: Frame| #[trigger]
        t.frames.contains_key(f) && t.frames[f] is Shared implies t.cpu_reaches(
        t.frames[f]->child,
        f,
    ) by {
        let child = s.frames[f]->child;
        let k = choose|k: Gfn| #[trigger]
            s.aspace(child).contains_key(k) && s.aspace(child)[k].frame == f;
        assert(t.aspace(child).contains_key(k) && t.aspace(child)[k].frame == f);
    }
    assert(t.domains.dom() =~= s.domains.dom());
    assert forall|v: VpRef, e: Event|
        t.has_vp(v) && #[trigger] t.vp(v).events.contains(e) implies t.permitted_source(
        v,
        e.source,
    ) by {
        assert(s.vp(v).events.contains(e));
        if let IrqSource::Device { device } = e.source {
            assert(t.domains[t.devices[device]].owner == s.domains[s.devices[device]].owner);
        }
    }
    assert forall|c: CpuId, q: PartitionId|
        t.cpus.contains_key(c) implies #[trigger] t.cpus[c].flushed_gen(q) <= t.last_gen by {
        assert(s.cpus[c].flushed_gen(q) <= s.last_gen);
    }
}

/// The children keep their address spaces and large pages, and the frames that they translate
/// to keep their states, so `inv_children` carries over.
pub proof fn lemma_children_kept(s: State, t: State)
    requires
        inv_children(s),
        forall|p: PartitionId|
            #![trigger t.partitions[p]]
            t.is_child(p) ==> {
                &&& s.is_child(p)
                &&& t.partitions[p].aspace == s.partitions[p].aspace
                &&& t.partitions[p].large == s.partitions[p].large
            },
        forall|f: Frame| #[trigger]
            s.frames.contains_key(f) && s.frames[f] is Shared ==> t.frames.contains_key(f)
                && t.frames[f] == s.frames[f],
    ensures
        inv_children(t),
{
    assert forall|q: PartitionId, x: Gfn|
        #![trigger t.aspace(q)[x]]
        t.is_child(q) && t.aspace(q).contains_key(x) implies {
        &&& t.frames.contains_key(t.aspace(q)[x].frame)
        &&& t.frames[t.aspace(q)[x].frame] == (FrameState::Shared { child: q })
        &&& t.aspace(q)[x].perms.wf()
    } by {
        assert(s.aspace(q)[x] == t.aspace(q)[x]);
    }
    assert forall|q: PartitionId, x1: Gfn, x2: Gfn|
        #![trigger t.aspace(q)[x1], t.aspace(q)[x2]]
        {
            &&& t.is_child(q)
            &&& t.aspace(q).contains_key(x1)
            &&& t.aspace(q).contains_key(x2)
            &&& t.aspace(q)[x1].frame == t.aspace(q)[x2].frame
        } implies x1 == x2 by {
        assert(s.aspace(q)[x1] == t.aspace(q)[x1] && s.aspace(q)[x2] == t.aspace(q)[x2]);
    }
    assert forall|q: PartitionId, c: Gfn|
        #![trigger t.partitions[q].large.contains(c)]
        t.is_child(q) && t.partitions[q].large.contains(c) implies large_mapped(t.aspace(q), c) by {
        assert(s.partitions[q].large.contains(c));
    }
}

/// The aligned large page that holds guest frame `x` starts where `x`'s aligned range does.
proof fn lemma_page_base(b: Gfn, x: Gfn)
    requires
        b % LARGE_PAGE_FRAMES == 0,
        in_page(b, x),
    ensures
        b == x - x % LARGE_PAGE_FRAMES,
{
}

/// A guest frame that `in_large` rules out lies in none of the child's large pages.
proof fn lemma_outside_large(s: State, p: PartitionId, g: Gfn)
    requires
        inv(s),
        s.is_child(p),
        !in_large(s, p, g),
    ensures
        forall|b: Gfn| #[trigger] s.partitions[p].large.contains(b) ==> !in_page(b, g),
{
    assert forall|b: Gfn| #[trigger] s.partitions[p].large.contains(b) implies !in_page(b, g) by {
        if in_page(b, g) {
            lemma_large(s.aspace(p), b);
            lemma_page_base(b, g);
        }
    }
}

/// What `large_mapped` says of the large page at `c`.
pub proof fn lemma_large(a: Map<Gfn, Mapping>, c: Gfn)
    requires
        large_mapped(a, c),
    ensures
        c % LARGE_PAGE_FRAMES == 0,
        a.contains_key(c),
        a[c].frame % LARGE_PAGE_FRAMES == 0,
        forall|x: Gfn|
            #![trigger a.contains_key(x)]
            in_page(c, x) ==> {
                &&& a.contains_key(x)
                &&& a[x].frame == a[c].frame + (x - c)
                &&& a[x].perms == a[c].perms
            },
{
    reveal(large_mapped);
}

/// A large page is one when it says what `large_mapped` says.
pub proof fn lemma_large_intro(a: Map<Gfn, Mapping>, c: Gfn)
    requires
        c % LARGE_PAGE_FRAMES == 0,
        a.contains_key(c),
        a[c].frame % LARGE_PAGE_FRAMES == 0,
        forall|x: Gfn|
            #![trigger a.contains_key(x)]
            in_page(c, x) ==> {
                &&& a.contains_key(x)
                &&& a[x].frame == a[c].frame + (x - c)
                &&& a[x].perms == a[c].perms
            },
    ensures
        large_mapped(a, c),
{
    reveal(large_mapped);
}

/// A large page stays one when the address space keeps the translations of its guest frames.
pub proof fn lemma_large_kept(a: Map<Gfn, Mapping>, b: Map<Gfn, Mapping>, c: Gfn)
    requires
        large_mapped(a, c),
        forall|x: Gfn|
            #![trigger b.contains_key(x)]
            in_page(c, x) ==> b.contains_key(x) && b[x] == a[x],
    ensures
        large_mapped(b, c),
{
    lemma_large(a, c);
    assert(in_page(c, c) && b.contains_key(c));
    assert forall|x: Gfn| #![trigger b.contains_key(x)] in_page(c, x) implies {
        &&& b.contains_key(x)
        &&& b[x].frame == b[c].frame + (x - c)
        &&& b[x].perms == b[c].perms
    } by {
        assert(a.contains_key(x));
    }
    lemma_large_intro(b, c);
}

} // verus!
