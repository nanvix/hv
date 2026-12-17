// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::hypercall::spec::drop_frame;
use crate::invariant::*;
use crate::state::proofs::*;

verus! {

/// A deposit of root frame `f` drops it from the root's space and identity domain, and keeps
/// what `inv_root` says of the frame of all ones and of the hidden functions' ECAM pages.
proof fn lemma_root_deposit(s: State, f: Frame)
    requires
        inv_root(s),
        s.frames.contains_key(f),
        s.frames[f] is Root,
    ensures
        ({
            let frames = s.frames.insert(f, FrameState::HvPool { user: None });
            &&& root_space(frames, s.platform) == drop_frame(root_space(s.frames, s.platform), f)
            &&& root_domain(frames, s.platform) == drop_frame(root_domain(s.frames, s.platform), f)
            &&& s.platform.ones matches Some(o) ==> frames.contains_key(o) && frames[o] is Reserved
            &&& forall|h: Frame| #[trigger]
                hidden_pages(s.platform).contains(h) ==> frames.contains_key(h) && frames[h] is Hv
        }),
{
    let frames = s.frames.insert(f, FrameState::HvPool { user: None });
    assert(root_space(frames, s.platform) =~= drop_frame(root_space(s.frames, s.platform), f));
    assert(root_domain(frames, s.platform) =~= drop_frame(root_domain(s.frames, s.platform), f));
}

/// A withdrawal of pool frame `f` adds it to the root's space and identity domain, and keeps
/// what `inv_root` says of the frame of all ones and of the hidden functions' ECAM pages.
proof fn lemma_root_withdraw(s: State, f: Frame)
    requires
        inv_root(s),
        s.frames.contains_key(f),
        s.frames[f] is HvPool,
    ensures
        ({
            let frames = s.frames.insert(f, FrameState::Root);
            &&& root_space(frames, s.platform) == root_space(s.frames, s.platform).insert(
                f,
                Mapping { frame: f, perms: Perms::all() },
            )
            &&& root_domain(frames, s.platform) == root_domain(s.frames, s.platform).insert(
                f,
                Mapping { frame: f, perms: Perms::dma() },
            )
            &&& s.platform.ones matches Some(o) ==> frames.contains_key(o) && frames[o] is Reserved
            &&& forall|h: Frame| #[trigger]
                hidden_pages(s.platform).contains(h) ==> frames.contains_key(h) && frames[h] is Hv
        }),
{
    let frames = s.frames.insert(f, FrameState::Root);
    assert(root_space(frames, s.platform) =~= root_space(s.frames, s.platform).insert(
        f,
        Mapping { frame: f, perms: Perms::all() },
    ));
    assert(root_domain(frames, s.platform) =~= root_domain(s.frames, s.platform).insert(
        f,
        Mapping { frame: f, perms: Perms::dma() },
    ));
}

pub proof fn lemma_deposit(s: State, f: Frame)
    requires
        inv(s),
        deposit_valid(s, f),
    ensures
        inv(deposit(s, f)),
{
    let t = deposit(s, f);
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_vps(s, t);
    }
    lemma_run_pages_outside(s, t);
    assert(t.frames.dom() =~= s.frames.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.cpus.dom() =~= s.cpus.dom());
    lemma_root_deposit(s, f);
    assert(t.aspace(ROOT) == root_space(t.frames, t.platform));
    assert(t.domains[ROOT_DOMAIN].map == root_domain(t.frames, t.platform));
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
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_vps(s, t);
    }
    assert(t.frames.dom() =~= s.frames.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.domains.dom() =~= s.domains.dom());
    lemma_root_withdraw(s, f);
    assert(t.aspace(ROOT) == root_space(t.frames, t.platform));
    assert(t.domains[ROOT_DOMAIN].map == root_domain(t.frames, t.platform));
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
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_vps(s, t);
    }
    lemma_run_pages_outside(s, t);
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
    lemma_root_kept(s, t.frames);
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
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_vps(s, t);
    }
    lemma_run_pages_kept(s, t);
    lemma_outside_large(s, p, g);
    assert(t.frames.dom() =~= s.frames.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.cpus.dom() =~= s.cpus.dom());
    lemma_root_kept(s, t.frames);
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
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_vps(s, t);
    }
    lemma_run_pages_kept(s, t);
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

/// Two aligned large pages that share a guest frame are the same page.
proof fn lemma_same_page(b: Gfn, c: Gfn, x: Gfn)
    requires
        b % LARGE_PAGE_FRAMES == 0,
        c % LARGE_PAGE_FRAMES == 0,
        in_page(b, x),
        in_page(c, x),
    ensures
        b == c,
{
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

pub proof fn lemma_map_large(s: State, p: PartitionId, g: Gfn, f: Frame, perms: Perms)
    requires
        inv(s),
        map_large_valid(s, p, g, f, perms),
    ensures
        inv(map_large(s, p, g, f, perms)),
{
    broadcast use vstd::set_lib::range_set_properties;

    let a = s.aspace(p);
    let t = map_large(s, p, g, f, perms);
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_vps(s, t);
    }
    lemma_run_pages_outside(s, t);
    let b = t.aspace(p);
    // The page's guest frames translate to the frames from `f`; the other translations stay.
    assert forall|x: Gfn| #[trigger] b.contains_key(x) == (a.contains_key(x) || in_page(g, x)) by {
        assert(large_page(g).contains(x) == in_page(g, x));
    }
    assert forall|x: Gfn| in_page(g, x) implies #[trigger] b[x] == (Mapping {
        frame: (f + (x - g)) as nat,
        perms,
    }) by {
        assert(large_page(g).contains(x));
    }
    assert forall|x: Gfn| #[trigger] a.contains_key(x) implies !in_page(g, x) && b[x] == a[x] by {
        assert(!large_page(g).contains(x));
    }
    assert(t.frames.dom() =~= s.frames.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    lemma_root_kept(s, t.frames);
    assert forall|h: Frame| #[trigger]
        t.frames.contains_key(h) && t.frames[h] is Shared implies t.cpu_reaches(
        t.frames[h]->child,
        h,
    ) by {
        if in_page(f, h) {
            let x = (g + (h - f)) as nat;
            assert(in_page(g, x));
            assert(b.contains_key(x) && b[x].frame == h);
        } else {
            let child = s.frames[h]->child;
            let k = choose|k: Gfn| #[trigger]
                s.aspace(child).contains_key(k) && s.aspace(child)[k].frame == h;
            assert(t.aspace(child).contains_key(k) && t.aspace(child)[k].frame == h);
        }
    }
    // The new translations go to the page's frames, which were root RAM; the old ones go to
    // shared frames, so outside the page.
    assert forall|q: PartitionId, x: Gfn|
        #![trigger t.aspace(q)[x]]
        t.is_child(q) && t.aspace(q).contains_key(x) implies {
        &&& t.frames.contains_key(t.aspace(q)[x].frame)
        &&& t.frames[t.aspace(q)[x].frame] == (FrameState::Shared { child: q })
        &&& t.aspace(q)[x].perms.wf()
    } by {
        if q == p && in_page(g, x) {
            let h = (f + (x - g)) as nat;
            assert(in_page(f, h));
            assert(s.frames.contains_key(h));
        } else {
            assert(s.aspace(q).contains_key(x));
            let h = s.aspace(q)[x].frame;
            assert(s.frames[h] == (FrameState::Shared { child: q }));
            if in_page(f, h) {
                assert(s.frames.contains_key(h));
            }
        }
    }
    assert forall|q: PartitionId, x1: Gfn, x2: Gfn|
        #![trigger t.aspace(q)[x1], t.aspace(q)[x2]]
        {
            &&& t.is_child(q)
            &&& t.aspace(q).contains_key(x1)
            &&& t.aspace(q).contains_key(x2)
            &&& t.aspace(q)[x1].frame == t.aspace(q)[x2].frame
        } implies x1 == x2 by {
        if q == p {
            if in_page(g, x1) && !in_page(g, x2) {
                let h = (f + (x1 - g)) as nat;
                assert(in_page(f, h) && s.frames.contains_key(h));
                assert(s.frames[a[x2].frame] == (FrameState::Shared { child: p }));
            } else if in_page(g, x2) && !in_page(g, x1) {
                let h = (f + (x2 - g)) as nat;
                assert(in_page(f, h) && s.frames.contains_key(h));
                assert(s.frames[a[x1].frame] == (FrameState::Shared { child: p }));
            } else if !in_page(g, x1) && !in_page(g, x2) {
                assert(s.aspace(p)[x1].frame == s.aspace(p)[x2].frame);
            }
        }
    }
    assert forall|c: Gfn| #[trigger] t.partitions[p].large.contains(c) implies large_mapped(
        b,
        c,
    ) by {
        if c == g {
            assert(in_page(g, g));
            assert forall|x: Gfn| #![trigger b.contains_key(x)] in_page(g, x) implies {
                &&& b.contains_key(x)
                &&& b[x].frame == b[g].frame + (x - g)
                &&& b[x].perms == b[g].perms
            } by {}
            lemma_large_intro(b, g);
        } else {
            lemma_large(a, c);
            lemma_large_kept(a, b, c);
        }
    }
    assert forall|c: CpuId, e: TlbEntry|
        t.cpus.contains_key(c) && #[trigger] t.cpus[c].tlb.contains(e) && !t.tlb_current(
            e,
        ) implies {
        &&& t.running(c).partition != e.partition
        &&& t.partitions.contains_key(e.partition) ==> t.cpus[c].flushed_gen(e.partition)
            < t.partitions[e.partition].ept_gen
    } by {
        if e.partition == p && a.contains_key(e.gfn) {
            assert(b[e.gfn] == a[e.gfn]);
        }
        assert(!s.tlb_current(e));
    }
}

pub proof fn lemma_unmap_large(s: State, p: PartitionId, g: Gfn)
    requires
        inv(s),
        unmap_large_valid(s, p, g),
    ensures
        inv(unmap_large(s, p, g)),
{
    broadcast use vstd::set_lib::range_set_properties;

    let a = s.aspace(p);
    let t = unmap_large(s, p, g);
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_vps(s, t);
    }
    lemma_run_pages_kept(s, t);
    let b = t.aspace(p);
    // The page's guest frames lose their translations; the others keep theirs.
    assert forall|x: Gfn| #[trigger] b.contains_key(x) == (a.contains_key(x) && !in_page(g, x)) by {
        assert(large_page(g).contains(x) == in_page(g, x));
    }
    assert forall|x: Gfn| #[trigger] b.contains_key(x) implies b[x] == a[x] by {
        assert(!large_page(g).contains(x));
    }
    // A freed frame was shared with `p`, through one of the page's guest frames.
    assert forall|h: Frame| #[trigger] frees(s, p, g, h) implies s.frames.contains_key(h)
        && s.frames[h] == (FrameState::Shared { child: p }) by {
        let x = choose|x: Gfn| #[trigger] a.contains_key(x) && in_page(g, x) && a[x].frame == h;
        assert(s.aspace(p)[x].frame == h);
    }
    assert(t.frames.dom() =~= s.frames.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.cpus.dom() =~= s.cpus.dom());
    assert(t.domains.dom() =~= s.domains.dom());
    lemma_root_kept(s, t.frames);
    assert forall|h: Frame| #[trigger]
        t.frames.contains_key(h) && t.frames[h] is Shared implies t.cpu_reaches(
        t.frames[h]->child,
        h,
    ) by {
        let child = s.frames[h]->child;
        let k = choose|k: Gfn| #[trigger]
            s.aspace(child).contains_key(k) && s.aspace(child)[k].frame == h;
        if child == p && in_page(g, k) {
            assert(frees(s, p, g, h));
        }
        assert(t.aspace(child).contains_key(k) && t.aspace(child)[k].frame == h);
    }
    // A kept translation's frame isn't freed: no two guest frames share a frame.
    assert forall|x: Gfn| #[trigger] b.contains_key(x) implies !frees(s, p, g, a[x].frame) by {
        if frees(s, p, g, a[x].frame) {
            let y = choose|y: Gfn| #[trigger]
                a.contains_key(y) && in_page(g, y) && a[y].frame == a[x].frame;
            assert(s.aspace(p)[x].frame == s.aspace(p)[y].frame);
        }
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
            assert(!frees(s, p, g, a[x].frame));
        }
    }
    // The other large pages lie outside the cleared range.
    assert forall|c: Gfn| #[trigger] t.partitions[p].large.contains(c) implies large_mapped(
        b,
        c,
    ) by {
        assert(s.partitions[p].large.contains(c) && c != g);
        lemma_large(a, c);
        assert forall|x: Gfn| #![trigger b.contains_key(x)] in_page(c, x) implies !in_page(
            g,
            x,
        ) by {
            if in_page(g, x) {
                lemma_same_page(c, g, x);
            }
        }
        lemma_large_kept(a, b, c);
    }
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

pub proof fn lemma_protect_large(s: State, p: PartitionId, g: Gfn, perms: Perms)
    requires
        inv(s),
        protect_large_valid(s, p, g, perms),
    ensures
        inv(protect_large(s, p, g, perms)),
{
    let a = s.aspace(p);
    let t = protect_large(s, p, g, perms);
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_vps(s, t);
    }
    lemma_run_pages_kept(s, t);
    let b = t.aspace(p);
    lemma_large(a, g);
    assert(b.dom() =~= a.dom());
    assert(t.partitions.dom() =~= s.partitions.dom());
    assert(t.cpus.dom() =~= s.cpus.dom());
    assert(t.domains.dom() =~= s.domains.dom());
    assert forall|q: PartitionId, x: Gfn|
        #![trigger t.aspace(q)[x]]
        t.is_child(q) && t.aspace(q).contains_key(x) implies {
        &&& t.frames.contains_key(t.aspace(q)[x].frame)
        &&& t.frames[t.aspace(q)[x].frame] == (FrameState::Shared { child: q })
        &&& t.aspace(q)[x].perms.wf()
    } by {
        assert(s.aspace(q).contains_key(x));
        if q == p {
            assert(b[x].frame == a[x].frame);
        } else {
            assert(s.aspace(q)[x] == t.aspace(q)[x]);
        }
    }
    assert forall|h: Frame| #[trigger]
        t.frames.contains_key(h) && t.frames[h] is Shared implies t.cpu_reaches(
        t.frames[h]->child,
        h,
    ) by {
        let child = s.frames[h]->child;
        let k = choose|k: Gfn| #[trigger]
            s.aspace(child).contains_key(k) && s.aspace(child)[k].frame == h;
        assert(t.aspace(child).contains_key(k) && t.aspace(child)[k].frame == h);
    }
    // The page's guest frames all get rights `perms`; the other large pages lie outside it.
    assert forall|c: Gfn| #[trigger] t.partitions[p].large.contains(c) implies large_mapped(
        b,
        c,
    ) by {
        lemma_large(a, c);
        if c == g {
            assert(in_page(g, g));
            assert forall|x: Gfn| #![trigger b.contains_key(x)] in_page(g, x) implies {
                &&& b.contains_key(x)
                &&& b[x].frame == b[g].frame + (x - g)
                &&& b[x].perms == b[g].perms
            } by {
                assert(a.contains_key(x));
            }
            lemma_large_intro(b, g);
        } else {
            assert forall|x: Gfn| #![trigger b.contains_key(x)] in_page(c, x) implies !in_page(
                g,
                x,
            ) by {
                if in_page(g, x) {
                    lemma_same_page(c, g, x);
                }
            }
            lemma_large_kept(a, b, c);
        }
    }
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

} // verus!
