// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VMX's instance of T4's cache model (`crate::cache::CacheModel`): hv-hwspec's TLB model, where
//! the EPT pointer names the root and its EPTRTA tags what's cached under it, with the facts that
//! the EPT cache proves (`cache`).

use vstd::prelude::*;

use hv_hwspec::addr::{PhysMem, frame_number};
use hv_hwspec::ept::{EptCaps, EptTranslation, ept_is_leaf, ept_phys_addr, ept_present, eptrta};
use hv_hwspec::table::entry_addr;
use hv_hwspec::tlb::{
    CombinedCached, GuestPhysCached, InveptType, TlbContext, TlbState, invept, tlb_evicts, tlb_fill,
};

use super::Ept;
use super::cache;
use crate::cache::{CacheModel, walks_ok};
use crate::table::spec::{dropped, unvisited, walk_wf};

verus! {

/// VMX's processor, whose cache hv-hwspec's TLB model describes.
pub struct EptCache;

impl CacheModel for EptCache {
    type F = Ept;

    type State = TlbState;

    type Ctx = TlbContext;

    type Caps = EptCaps;

    open spec fn root(ptr: u64) -> u64 {
        eptrta(ptr)
    }

    open spec fn ptr(ctx: TlbContext) -> u64 {
        ctx.eptp
    }

    open spec fn ptr_ok(ptr: u64, caps: EptCaps, max_leaf: nat, max_phys: u64) -> bool {
        cache::eptp_ok(ptr, caps, max_leaf, max_phys)
    }

    open spec fn dead_ok(pm: PhysMem, dead: Set<u64>) -> bool {
        cache::dead_ok(pm, dead)
    }

    open spec fn ok(
        s: TlbState,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: EptCaps,
        ptr: u64,
    ) -> bool {
        cache::tlb_ok(s, h, n, fi, dead, caps, ptr)
    }

    open spec fn tagged(s: TlbState, tags: spec_fn(u64) -> bool) -> bool {
        &&& forall|g: GuestPhysCached| #[trigger] s.guest_phys.contains(g) ==> tags(g.eptrta)
        &&& forall|m: CombinedCached| #[trigger] s.combined.contains(m) ==> tags(m.eptrta)
    }

    open spec fn within(s2: TlbState, s: TlbState, root: u64) -> bool {
        &&& forall|g: GuestPhysCached| #[trigger]
            s2.guest_phys.contains(g) && g.eptrta == root ==> s.guest_phys.contains(g)
        &&& forall|m: CombinedCached| #[trigger]
            s2.combined.contains(m) && m.eptrta == root ==> s.combined.contains(m)
    }

    open spec fn fill(
        pm: PhysMem,
        caps: EptCaps,
        ctx: TlbContext,
        s: TlbState,
        s2: TlbState,
    ) -> bool {
        tlb_fill(pm, caps, ctx, s, s2)
    }

    open spec fn evicts(s: TlbState, s2: TlbState) -> bool {
        tlb_evicts(s, s2)
    }

    open spec fn flushes(s: TlbState, s2: TlbState, ptr: u64) -> bool {
        ||| invept(s, s2, InveptType::SingleContext, ptr)
        ||| invept(s, s2, InveptType::AllContext, ptr)
    }

    proof fn lemma_ok_within(
        s: TlbState,
        s2: TlbState,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: EptCaps,
        ptr: u64,
    ) {
    }

    proof fn lemma_ok_clean(
        s: TlbState,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: EptCaps,
        ptr: u64,
    ) {
    }

    proof fn lemma_ok_prefix(
        s: TlbState,
        h: Seq<Map<u64, Seq<u64>>>,
        h2: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        caps: EptCaps,
        ptr: u64,
    ) {
        assert forall|c: GuestPhysCached| #[trigger]
            s.guest_phys.contains(c) && c.eptrta == eptrta(ptr) implies {
            &&& exists|k: int| fi <= k <= n && #[trigger] cache::read_from(h2[k], caps, ptr, c)
            &&& !ept_is_leaf(c.entry, c.level) ==> cache::read_from(h2[n], caps, ptr, c)
                || dead.contains(cache::target(c))
        } by {
            let k = choose|k: int| fi <= k <= n && #[trigger] cache::read_from(h[k], caps, ptr, c);
            assert(h2[k] == h[k]);
            assert(h2[n] == h[n]);
        }
        assert forall|m: CombinedCached| #[trigger]
            s.combined.contains(m) && m.eptrta == eptrta(ptr) implies exists|
            k: int,
            gpa: u64,
            t: EptTranslation,
        |
            fi <= k <= n && #[trigger] cache::translated(h2[k], ptr, gpa, t) && frame_number(
                m.frame,
            ) == frame_number(ept_phys_addr(t, gpa)) && m.perms.within(t.perms) by {
            let (k, gpa, t) = choose|k: int, gpa: u64, t: EptTranslation|
                fi <= k <= n && #[trigger] cache::translated(h[k], ptr, gpa, t) && frame_number(
                    m.frame,
                ) == frame_number(ept_phys_addr(t, gpa)) && m.perms.within(t.perms);
            assert(h2[k] == h[k]);
            assert(cache::translated(h2[k], ptr, gpa, t));
        }
    }

    proof fn lemma_tagged_more(
        s: TlbState,
        tags: spec_fn(u64) -> bool,
        tags2: spec_fn(u64) -> bool,
    ) {
    }

    proof fn lemma_tagged_and(
        s: TlbState,
        tags: spec_fn(u64) -> bool,
        tags2: spec_fn(u64) -> bool,
    ) {
    }

    proof fn lemma_dead_ok(pm: PhysMem, dead: Set<u64>) {
        if cache::dead_ok(pm, dead) {
            assert forall|t: u64| #[trigger] dead.contains(t) implies cache::dead_ok(
                pm,
                set![t],
            ) by {
                assert forall|t2: u64, gpa: u64, level: nat|
                    set![t].contains(t2) implies !ept_present(
                    #[trigger] pm(entry_addr(t2, gpa, level)),
                ) by {
                    assert(t2 == t);
                }
            }
        }
        if forall|t: u64| #[trigger] dead.contains(t) ==> cache::dead_ok(pm, set![t]) {
            assert forall|t: u64, gpa: u64, level: nat| dead.contains(t) implies !ept_present(
                #[trigger] pm(entry_addr(t, gpa, level)),
            ) by {
                assert(cache::dead_ok(pm, set![t]));
                assert(set![t].contains(t));
            }
        }
    }

    proof fn lemma_evict(s: TlbState, s2: TlbState) {
    }

    proof fn lemma_evicts_refl(s: TlbState) {
    }

    proof fn lemma_flush(s: TlbState, s2: TlbState, ptr: u64) {
    }

    proof fn lemma_fill_within(
        pm: PhysMem,
        caps: EptCaps,
        ctx: TlbContext,
        s: TlbState,
        s2: TlbState,
        r: u64,
    ) {
    }

    proof fn lemma_fill_tagged(
        pm: PhysMem,
        caps: EptCaps,
        ctx: TlbContext,
        s: TlbState,
        s2: TlbState,
        tags: spec_fn(u64) -> bool,
    ) {
    }

    proof fn lemma_fill(
        pm: PhysMem,
        caps: EptCaps,
        ctx: TlbContext,
        s: TlbState,
        s2: TlbState,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        ptr: u64,
        max_leaf: nat,
        max_phys: u64,
    ) {
        assert forall|k: int| fi <= k <= n implies #[trigger] cache::walks_ok(
            h[k],
            ptr,
            max_leaf,
            max_phys,
        ) by {
            assert(walks_ok::<Self::F>(h[k], Self::root(ptr), max_leaf, max_phys));
            assert forall|gpa: u64| #[trigger]
                walk_wf::<Ept>(h[k], eptrta(ptr), 4, gpa, max_leaf, max_phys) by {
                assert(walk_wf::<Self::F>(h[k], Self::root(ptr), 4, gpa, max_leaf, max_phys));
            }
        }
        cache::lemma_fill(s, s2, ctx, h, n, fi, dead, caps, ptr, max_leaf, max_phys, pm);
    }

    proof fn lemma_steps(
        st: TlbState,
        h: Seq<Map<u64, Seq<u64>>>,
        s0: int,
        n: int,
        n2: int,
        fi: int,
        dead: Set<u64>,
        dead2: Set<u64>,
        caps: EptCaps,
        ptr: u64,
        max_leaf: nat,
        max_phys: u64,
        pms: spec_fn(int) -> PhysMem,
    ) {
        assert forall|k: int, t: u64|
            n <= k < n2 && #[trigger] cache::dropped(h, k, eptrta(ptr), t) implies dead2.contains(
            t,
        ) by {
            assert(dropped::<Ept>(h, k, eptrta(ptr), 4, t));
        }
        cache::lemma_steps(st, h, s0, n, n2, fi, dead, dead2, caps, ptr, max_leaf, max_phys, pms);
    }

    proof fn lemma_release(
        s: TlbState,
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        fi: int,
        dead: Set<u64>,
        t: u64,
        caps: EptCaps,
        ptr: u64,
        max_leaf: nat,
        max_phys: u64,
    ) {
        assert forall|k: int| fi <= k <= n implies #[trigger] cache::walks_ok(
            h[k],
            ptr,
            max_leaf,
            max_phys,
        ) by {
            assert(walks_ok::<Self::F>(h[k], Self::root(ptr), max_leaf, max_phys));
            assert forall|gpa: u64| #[trigger]
                walk_wf::<Ept>(h[k], eptrta(ptr), 4, gpa, max_leaf, max_phys) by {
                assert(walk_wf::<Self::F>(h[k], Self::root(ptr), 4, gpa, max_leaf, max_phys));
            }
        }
        assert forall|k: int| fi <= k <= n implies #[trigger] unvisited::<Ept>(
            h[k],
            eptrta(ptr),
            4,
            t,
        ) by {
            assert(unvisited::<Self::F>(h[k], Self::root(ptr), 4, t));
        }
        cache::lemma_release(s, h, n, fi, dead, t, caps, ptr, max_leaf, max_phys);
    }

    proof fn lemma_dropped(
        h: Seq<Map<u64, Seq<u64>>>,
        n: int,
        root: u64,
        max_leaf: nat,
        max_phys: u64,
        pm: PhysMem,
        gpa: u64,
        t: u64,
    ) {
        cache::lemma_dropped(h, n, root, max_leaf, max_phys, pm, gpa, t);
    }

    proof fn lemma_mem_kept(
        pm: PhysMem,
        pm2: PhysMem,
        mem: Map<u64, Seq<u64>>,
        dead: Set<u64>,
        written: spec_fn(u64) -> bool,
    ) {
        cache::lemma_mem_kept(pm, pm2, mem, dead, written);
    }
}

} // verus!
