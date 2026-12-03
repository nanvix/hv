// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Memory hypercalls (§4.5, §4.8), one frame, guest frame, or large page at a time, as the reps
//! of rep calls: deposit and withdraw a frame, and map, unmap, and protect a guest frame or a
//! 2 MiB large page (MapGpaPages' large-page flag).
use vstd::prelude::*;

use super::spec::*;
use crate::prim::*;
use crate::state::*;

pub mod proofs;

verus! {

/// The frame to deposit is root-owned RAM: not shared, reserved, or hv's, and no run page.
pub open spec fn deposit_valid(s: State, f: Frame) -> bool {
    s.frames.contains_key(f) && s.frames[f] is Root && !s.in_run_page(f)
}

/// Depositing frame `f` into hv's pool (§4.5). Before hv uses it, it removes the frame from the
/// root's address space and device domains, gives the root the next generation, flushes the root
/// on every CPU that runs it, and drains the IOTLBs. CPUs running a child flush the root when
/// they return to it.
pub open spec fn deposit(s: State, f: Frame) -> State {
    State {
        frames: s.frames.insert(f, FrameState::HvPool { user: None }),
        domains: Map::new(
            s.domains.dom(),
            |d: DomainId| Domain { map: drop_frame(s.domains[d].map, f), ..s.domains[d] },
        ),
        iotlb: s.iotlb.filter(|e: IotlbEntry| e.mapping.frame != f),
        ..s.shrunk(ROOT, drop_frame(s.aspace(ROOT), f))
    }
}

/// The frame to withdraw is a free pool frame. hv picks it: the root asks for frames back, and
/// the call's outputs say which ones it got.
pub open spec fn withdraw_valid(s: State, f: Frame) -> bool {
    s.frames.contains_key(f) && s.frames[f] == (FrameState::HvPool { user: None })
}

/// Withdrawing free pool frame `f` returns it to the root: its address space and its identity
/// domain translate it again. Adding a translation needs no invalidation.
pub open spec fn withdraw(s: State, f: Frame) -> State {
    let root = s.partitions[ROOT];
    let domain = s.domains[ROOT_DOMAIN];
    State {
        frames: s.frames.insert(f, FrameState::Root),
        partitions: s.partitions.insert(
            ROOT,
            Partition {
                aspace: root.aspace.insert(f, Mapping { frame: f, perms: Perms::all() }),
                ..root
            },
        ),
        domains: s.domains.insert(
            ROOT_DOMAIN,
            Domain {
                map: domain.map.insert(f, Mapping { frame: f, perms: Perms::dma() }),
                ..domain
            },
        ),
        ..s
    }
}

/// The guest frames that hv can map are below it: the guest-physical addresses of the width that
/// the limits discovery leaf reports (`abi::guest_width`), divided by the page size.
#[verifier::opaque]
pub open spec fn max_gfn() -> nat {
    vstd::arithmetic::power2::pow2(crate::abi::guest_width()) / 4096
}

/// Mapping guest frame `g` of child `p` to frame `f` with rights `perms`: `g` is a mappable
/// guest frame that isn't mapped yet, and `f` is root-owned RAM (§4.5) and no run page.
pub open spec fn map_valid(s: State, p: PartitionId, g: Gfn, f: Frame, perms: Perms) -> bool {
    &&& s.is_child(p)
    &&& perms.wf()
    &&& g < max_gfn()
    &&& !s.aspace(p).contains_key(g)
    &&& s.frames.contains_key(f)
    &&& s.frames[f] is Root
    &&& !s.in_run_page(f)
}

/// Mapping shares the frame with the child (§4.5). The root keeps its access to it, from its
/// CPUs and its devices alike. Adding a translation needs no invalidation.
pub open spec fn map(s: State, p: PartitionId, g: Gfn, f: Frame, perms: Perms) -> State {
    State {
        frames: s.frames.insert(f, FrameState::Shared { child: p }),
        ..s.with_partition(
            p,
            Partition {
                aspace: s.aspace(p).insert(g, Mapping { frame: f, perms }),
                ..s.partitions[p]
            },
        )
    }
}

/// Guest frame `g` of child `p` is mapped, so it can be unmapped or protected.
pub open spec fn unmap_valid(s: State, p: PartitionId, g: Gfn) -> bool {
    s.is_child(p) && s.aspace(p).contains_key(g)
}

/// Device domain `d` belongs to partition `p`.
pub open spec fn owned_by(s: State, d: DomainId, p: PartitionId) -> bool {
    s.domains.contains_key(d) && s.domains[d].owner == p
}

/// The device domains after `update` applies to partition `p`'s domains.
pub open spec fn update_domains(
    s: State,
    p: PartitionId,
    update: spec_fn(Map<Gfn, Mapping>) -> Map<Gfn, Mapping>,
) -> Map<DomainId, Domain> {
    Map::new(
        s.domains.dom(),
        |d: DomainId|
            if s.domains[d].owner == p {
                Domain { map: update(s.domains[d].map), ..s.domains[d] }
            } else {
                s.domains[d]
            },
    )
}

/// Unmapping guest frame `g` from child `p` returns its frame to the root (§4.5, T4). Before it
/// returns, hv removes the translation from the child's address space and device domains, gives
/// the child the next generation, has every CPU running the child flush (the NMI kick and ack),
/// and drains the IOTLBs. Other CPUs flush when they next dispatch the child.
pub open spec fn unmap(s: State, p: PartitionId, g: Gfn) -> State {
    State {
        frames: s.frames.insert(s.aspace(p)[g].frame, FrameState::Root),
        domains: update_domains(s, p, |m: Map<Gfn, Mapping>| m.remove(g)),
        iotlb: s.iotlb.filter(|e: IotlbEntry| !(owned_by(s, e.domain, p) && e.gfn == g)),
        ..s.shrunk(p, s.aspace(p).remove(g))
    }
}

/// `m` with the translation of `g`, if any, limited to rights `perms`.
pub open spec fn restrict_rights(m: Map<Gfn, Mapping>, g: Gfn, perms: Perms) -> Map<Gfn, Mapping> {
    if m.contains_key(g) {
        m.insert(g, Mapping { perms: m[g].perms.and(perms), ..m[g] })
    } else {
        m
    }
}

/// Giving guest frame `g` of child `p` rights `perms` follows the unmap protocol, since rights
/// may shrink (§4.5); its device domains keep only the rights both grant.
pub open spec fn protect(s: State, p: PartitionId, g: Gfn, perms: Perms) -> State {
    let a = s.aspace(p);
    State {
        domains: update_domains(s, p, |m: Map<Gfn, Mapping>| restrict_rights(m, g, perms)),
        iotlb: s.iotlb.filter(|e: IotlbEntry| !(owned_by(s, e.domain, p) && e.gfn == g)),
        ..s.shrunk(p, a.insert(g, Mapping { perms, ..a[g] }))
    }
}

/// Guest frame `g` lies in the large page at `b`.
pub open spec fn in_page(b: Gfn, g: Gfn) -> bool {
    b <= g < b + LARGE_PAGE_FRAMES
}

/// The guest frames of the large page at `b`.
pub open spec fn large_page(b: Gfn) -> Set<Gfn> {
    Set::<nat>::range(b, b + LARGE_PAGE_FRAMES)
}

/// Guest frame `g` of partition `p` lies in one of its large pages. Large pages start at aligned
/// guest frames, so that's the one at the start of `g`'s aligned 2 MiB range. A 4 KiB unmap or
/// protect fails there, since it would split the large page.
pub open spec fn in_large(s: State, p: PartitionId, g: Gfn) -> bool {
    s.partitions[p].large.contains((g - g % LARGE_PAGE_FRAMES) as nat)
}

/// Mapping the large page at guest frame `g` of child `p` to the 512 frames from `f`, with
/// rights `perms` (MapGpaPages' large-page flag): `g` and `f` are aligned, the page is below
/// `max_gfn`, none of its guest frames is mapped yet, and its frames are root-owned RAM and no
/// run pages, as for a 4 KiB page.
pub open spec fn map_large_valid(s: State, p: PartitionId, g: Gfn, f: Frame, perms: Perms) -> bool {
    &&& s.is_child(p)
    &&& perms.wf()
    &&& g % LARGE_PAGE_FRAMES == 0
    &&& f % LARGE_PAGE_FRAMES == 0
    &&& g + LARGE_PAGE_FRAMES <= max_gfn()
    &&& forall|x: Gfn|
        #![trigger s.aspace(p).contains_key(x)]
        in_page(g, x) ==> !s.aspace(p).contains_key(x)
    &&& forall|h: Frame|
        #![trigger s.frames.contains_key(h)]
        in_page(f, h) ==> {
            &&& s.frames.contains_key(h)
            &&& s.frames[h] is Root
            &&& !s.in_run_page(h)
        }
}

/// Mapping a large page shares its 512 frames with the child, each from one guest frame, as one
/// EPT leaf. Like a 4 KiB mapping, it needs no invalidation.
pub open spec fn map_large(s: State, p: PartitionId, g: Gfn, f: Frame, perms: Perms) -> State {
    State {
        frames: Map::new(
            s.frames.dom(),
            |h: Frame|
                if in_page(f, h) {
                    FrameState::Shared { child: p }
                } else {
                    s.frames[h]
                },
        ),
        ..s.with_partition(
            p,
            Partition {
                aspace: s.aspace(p).union_prefer_right(
                    Map::new(
                        large_page(g),
                        |x: Gfn| Mapping { frame: (f + (x - g)) as nat, perms },
                    ),
                ),
                large: s.partitions[p].large.insert(g),
                ..s.partitions[p]
            },
        )
    }
}

/// A large unmap at guest frame `g` is aligned. It never fails for a child, however its range
/// was mapped.
pub open spec fn unmap_large_valid(s: State, p: PartitionId, g: Gfn) -> bool {
    s.is_child(p) && g % LARGE_PAGE_FRAMES == 0
}

/// Child `p` translates some guest frame of the large page at `g`, so a large unmap there has
/// something to do; it skips otherwise.
pub open spec fn maps_any(s: State, p: PartitionId, g: Gfn) -> bool {
    exists|x: Gfn| #[trigger] s.aspace(p).contains_key(x) && in_page(g, x)
}

/// Child `p` translates a guest frame of the large page at `g` to frame `h`.
pub open spec fn frees(s: State, p: PartitionId, g: Gfn, h: Frame) -> bool {
    exists|x: Gfn| #[trigger]
        s.aspace(p).contains_key(x) && in_page(g, x) && s.aspace(p)[x].frame == h
}

/// Unmapping the large page at guest frame `g` from child `p` clears its aligned 2 MiB range,
/// however it was mapped: as a large page, or as 4 KiB pages. Their frames return to the root,
/// and the rest follows the unmap protocol (§4.5, T4), with one new generation for the range.
pub open spec fn unmap_large(s: State, p: PartitionId, g: Gfn) -> State {
    let t = s.shrunk(p, s.aspace(p).remove_keys(large_page(g)));
    State {
        frames: Map::new(
            s.frames.dom(),
            |h: Frame|
                if frees(s, p, g, h) {
                    FrameState::Root
                } else {
                    s.frames[h]
                },
        ),
        partitions: t.partitions.insert(
            p,
            Partition { large: s.partitions[p].large.remove(g), ..t.partitions[p] },
        ),
        domains: update_domains(s, p, |m: Map<Gfn, Mapping>| m.remove_keys(large_page(g))),
        iotlb: s.iotlb.filter(|e: IotlbEntry| !(owned_by(s, e.domain, p) && in_page(g, e.gfn))),
        ..t
    }
}

/// A large protect at guest frame `g` needs a large page there, and valid rights.
pub open spec fn protect_large_valid(s: State, p: PartitionId, g: Gfn, perms: Perms) -> bool {
    s.is_child(p) && s.partitions[p].large.contains(g) && perms.wf()
}

/// `m` with the translations of the large page at `g` limited to rights `perms`.
pub open spec fn restrict_page(m: Map<Gfn, Mapping>, g: Gfn, perms: Perms) -> Map<Gfn, Mapping> {
    Map::new(
        m.dom(),
        |x: Gfn|
            if in_page(g, x) {
                Mapping { perms: m[x].perms.and(perms), ..m[x] }
            } else {
                m[x]
            },
    )
}

/// Giving the large page at guest frame `g` of child `p` rights `perms` changes all of its guest
/// frames at once, so it stays one EPT leaf, and follows the unmap protocol (§4.5).
pub open spec fn protect_large(s: State, p: PartitionId, g: Gfn, perms: Perms) -> State {
    let a = s.aspace(p);
    State {
        domains: update_domains(s, p, |m: Map<Gfn, Mapping>| restrict_page(m, g, perms)),
        iotlb: s.iotlb.filter(|e: IotlbEntry| !(owned_by(s, e.domain, p) && in_page(g, e.gfn))),
        ..s.shrunk(
            p,
            Map::new(
                a.dom(),
                |x: Gfn|
                    if in_page(g, x) {
                        Mapping { perms, ..a[x] }
                    } else {
                        a[x]
                    },
            ),
        )
    }
}

} // verus!
