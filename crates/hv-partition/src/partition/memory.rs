// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The memory calls on a child's guest frames (§4.5, §4.8), one rep at a time, as the
//! dispatcher's rep loop runs them.
//!
//! Narrowing or removing a translation gives the child the next generation, and the reps of a
//! VMCALL execution leave the invalidation that they need pending. `end_reps` carries it out
//! once for all of them, before the call returns: every CPU that runs the child flushes it and
//! acks, and the others flush when they next enter it (the acked unmap of §4.5). The table is
//! locked for the whole execution, so no other call sees a translation that a rep changed, or a
//! frame that a rep returned to the root, before that invalidation.

use hv_mm::table::Owner;

use super::*;
use crate::ports::{LARGE_PAGE, MAX_GFN, Rights, Timeout};
#[cfg(verus_only)]
use hv_spec::hypercall::memory::proofs::lemma_large;
#[cfg(verus_only)]
use hv_spec::hypercall::memory::{
    in_large, in_page, map, map_large, max_gfn, protect, protect_large, unmap,
};
#[cfg(verus_only)]
use hv_spec::hypercall::rep::{rep_effect, rep_needs_memory, rep_ok, rep_output, rep_valid};
#[cfg(verus_only)]
use hv_spec::hypercall::{Output, Rep};
#[cfg(verus_only)]
use hv_spec::prim::Mapping;
#[cfg(verus_only)]
use hv_spec::state::FrameState;

#[cfg(verus_keep_ghost)]
pub(super) mod proofs;
#[cfg(test)]
mod tests;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu> Partitions<A, S, E, I> {
    /// Between calls, the table refines its state between reps too, before the first rep of an
    /// execution.
    pub proof fn lemma_begin_reps(&self, s: State)
        requires
            self.refines(s),
        ensures
            self.refines_reps(s),
    {
    }

    /// Ends the reps of a VMCALL execution: every CPU that runs the partition whose
    /// translations they removed or narrowed flushes it, and acks, and if they deposited frames,
    /// every IOMMU drops what it caches of them, before the call returns. If an IOMMU doesn't in
    /// time, it fails, and hv must stop: DMA to the frames may not have ended, and they're in the
    /// pool.
    pub fn end_reps(&mut self) -> (r: Result<(), Timeout>)
        requires
            old(self).wf(),
        ensures
            r is Ok ==> forall|s: State|
                #![trigger final(self).refines(s)]
                old(self).refines_reps(s) ==> final(self).refines(s),
    {
        let ghost before = *self;
        if let Some(p) = self.pending {
            self.cpus.wait(p);
            self.pending = None;
        }
        if self.root.drain {
            if self.root.iommu.drain().is_err() {
                return Err(Timeout);
            }
            self.root.drain = false;
        }
        proof {
            assert forall|s: State|
                #![trigger self.refines(s)]
                before.refines_reps(s) implies self.refines(s) by {
                proofs::lemma_ended(before, *self, s);
            }
        }
        Ok(())
    }

    /// Gives partition `p`, the root or a child, the next generation, after a rep removed or
    /// narrowed one of its translations, and leaves its invalidation pending, after carrying out
    /// the one that another partition left, if any.
    pub(super) fn pend(&mut self, p: u16)
        requires
            old(self).cpus.generation(p as nat) is Some,
            forall|q: nat| #[trigger] old(self).cpus.pending(q) == pends(old(self).pending, q),
        ensures
            final(self).frames == old(self).frames,
            final(self).children == old(self).children,
            final(self).root == old(self).root,
            final(self).pending == Some(p),
            final(self).cpus.last() == old(self).cpus.last() + 1,
            final(self).cpus.generation(p as nat) == Some(final(self).cpus.last()),
            forall|q: nat|
                q != p ==> #[trigger] final(self).cpus.generation(q) == old(self).cpus.generation(
                    q,
                ),
            forall|q: nat| #[trigger] final(self).cpus.pending(q) == (q == p),
    {
        match self.pending {
            Some(q) if q != p => self.cpus.wait(q),
            _ => {},
        }
        self.cpus.bump(p);
        self.pending = Some(p);
    }

    /// One rep of MapGpaPages: guest frame `gfn` of child `p`, which isn't mapped and is below the
    /// child's address width, translates to frame `frame`, the root's RAM and not shared, with
    /// rights `rights`, which are readable; the frame is shared with `p` from then on. With
    /// `large`, the rep maps the large page from guest frame `gfn` on, none of whose guest frames
    /// is mapped, to the 512 frames from `frame` on, all of them the root's RAM and not shared,
    /// as one whole (`LARGE_PAGE`); both are multiples of 512. The tables that the translation
    /// needs come from the pool, so the rep may fail with InsufficientMemory, and the root then
    /// deposits more and retries it. hv-abi fixes the address width, which hv-spec's ABI module
    /// relates to `MAX_GFN`.
    pub fn map_gpa(
        &mut self,
        p: u64,
        gfn: u64,
        frame: u64,
        rights: Rights,
        large: bool,
        pre: Ghost<State>,
    ) -> (r: (Result<(), Error>, Ghost<State>))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
            max_gfn() == MAX_GFN as nat,
        ensures
            final(self).refines_reps(r.1@),
            ({
                let rep = Rep::MapGpa {
                    partition: p as nat,
                    gfn: gfn as nat,
                    frame: frame as nat,
                    perms: rights@,
                    large,
                };
                match r.0 {
                    Ok(()) => rep_ok(pre@, rep, Output::None) && pool_moves(
                        rep_effect(pre@, rep, Output::None),
                        r.1@,
                    ),
                    Err(Error::InsufficientMemory) => rep_valid(pre@, rep) && rep_needs_memory(rep)
                        && pool_moves(pre@, r.1@),
                    Err(Error::Invalid(reason)) => {
                        &&& !rep_valid(pre@, rep)
                        &&& r.1@ == pre@
                        &&& map_refused(
                            pre@,
                            p as nat,
                            gfn as nat,
                            frame as nat,
                            rights@,
                            large,
                            reason,
                        )
                    },
                }
            }),
    {
        let i = match self.slot(p) {
            Some(i) => i,
            None => return (Err(Error::Invalid(Reason::Partition)), pre),
        };
        if large {
            return self.map_large_rep(i, gfn, frame, rights, pre);
        }
        if !rights.read || gfn >= MAX_GFN {
            return (Err(Error::Invalid(Reason::Parameter)), pre);
        }
        if self.child_at(i).space.lookup(gfn).is_some() {
            return (Err(Error::Invalid(Reason::InUse)), pre);
        }
        let table = self.frames.table();
        if frame >= table.frames() {
            return (Err(Error::Invalid(Reason::Access)), pre);
        }
        match table.owner(frame) {
            Owner::Root => {},
            Owner::Shared { .. } => return (Err(Error::Invalid(Reason::InUse)), pre),
            _ => return (Err(Error::Invalid(Reason::Access)), pre),
        }
        let ghost before = *self;
        let mut child = self.children[i].take().unwrap();
        let mapped = child.space.map(&mut self.frames, i as u16, gfn, frame, rights);
        self.children[i] = Some(child);
        let ghost mid = *self;
        proof {
            assert(mid.children@ =~= before.children@.update(i as int, mid.children@[i as int]));
        }
        if mapped.is_err() {
            proof {
                proofs::lemma_pool_only(before, mid, pre@, p as nat);
            }
            return (Err(Error::InsufficientMemory), Ghost(State { frames: self.frames@, ..pre@ }));
        }
        // The frame is the root's alone, so it's shared with the child from then on.

        let _shared = self.frames.share(frame, i as u16);
        proof {
            proofs::lemma_mapped(
                before,
                mid,
                *self,
                pre@,
                p as nat,
                gfn as nat,
                frame as nat,
                rights@,
                _shared,
            );
        }
        (
            Ok(()),
            Ghost(
                State {
                    frames: self.frames@,
                    ..map(pre@, p as nat, gfn as nat, frame as nat, rights@)
                },
            ),
        )
    }

    /// A MapGpaPages rep with the large-page flag, for child `p` in slot `i`.
    fn map_large_rep(
        &mut self,
        i: usize,
        gfn: u64,
        frame: u64,
        rights: Rights,
        pre: Ghost<State>,
    ) -> (r: (Result<(), Error>, Ghost<State>))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
            max_gfn() == MAX_GFN as nat,
            old(self).live(i as nat),
        ensures
            final(self).refines_reps(r.1@),
            ({
                let p = i as nat;
                let g = gfn as nat;
                let f = frame as nat;
                let rep = Rep::MapGpa {
                    partition: p,
                    gfn: g,
                    frame: f,
                    perms: rights@,
                    large: true,
                };
                match r.0 {
                    Ok(()) => rep_ok(pre@, rep, Output::None) && pool_moves(
                        rep_effect(pre@, rep, Output::None),
                        r.1@,
                    ),
                    Err(Error::InsufficientMemory) => rep_valid(pre@, rep) && rep_needs_memory(rep)
                        && pool_moves(pre@, r.1@),
                    Err(Error::Invalid(reason)) => {
                        &&& !rep_valid(pre@, rep)
                        &&& r.1@ == pre@
                        &&& map_refused(pre@, p, g, f, rights@, true, reason)
                    },
                }
            }),
    {
        let ghost p = i as nat;
        let ghost start = *self;
        proof {
            assert(pre@.partitions[p] == self.child_view(p));
            proofs::lemma_no_run_pages(*self, pre@);
        }
        if !rights.read || !gfn.is_multiple_of(LARGE_PAGE) || !frame.is_multiple_of(LARGE_PAGE)
            || gfn >= MAX_GFN || MAX_GFN - gfn < LARGE_PAGE {
            return (Err(Error::Invalid(Reason::Parameter)), pre);
        }
        if self.child_at(i).space.maps_any(gfn) {
            return (Err(Error::Invalid(Reason::InUse)), pre);
        }
        let table = self.frames.table();
        let limit = table.frames();
        if frame >= limit || limit - frame < LARGE_PAGE {
            proof {
                let h = if frame >= limit {
                    frame as nat
                } else {
                    limit as nat
                };
                assert(in_page(frame as nat, h) && !root_ram(pre@, h));
            }
            return (Err(Error::Invalid(Reason::Access)), pre);
        }
        let mut k: u64 = 0;
        while k < LARGE_PAGE
            invariant
                *self == start,
                start.refines_reps(pre@),
                k <= LARGE_PAGE,
                limit == table.spec_frames(),
                frame + LARGE_PAGE <= limit,
                table.wf(),
                table@ == pre@.frames,
                forall|h: nat|
                    frame <= h < frame + k ==> #[trigger] pre@.frames.contains_key(h)
                        && pre@.frames[h] is Root,
            decreases LARGE_PAGE - k,
        {
            let h = frame + k;
            proof {
                assert(in_page(frame as nat, h as nat));
                assert(pre@.frames.contains_key(h as nat));
            }
            let owner = table.owner(h);
            match owner {
                Owner::Root => {
                    proof {
                        assert(pre@.frames[h as nat] is Root);
                    }
                },
                Owner::Shared { .. } => return (Err(Error::Invalid(Reason::InUse)), pre),
                _ => {
                    proof {
                        assert(!root_ram(pre@, h as nat));
                    }
                    return (Err(Error::Invalid(Reason::Access)), pre);
                },
            }
            k += 1;
        }
        let ghost before = *self;
        let mut child = self.children[i].take().unwrap();
        let mapped = child.space.map_large(&mut self.frames, i as u16, gfn, frame, rights);
        self.children[i] = Some(child);
        let ghost mid = *self;
        proof {
            assert(mid.children@ =~= before.children@.update(i as int, mid.children@[i as int]));
        }
        if mapped.is_err() {
            proof {
                proofs::lemma_pool_only(before, mid, pre@, p);
            }
            return (Err(Error::InsufficientMemory), Ghost(State { frames: self.frames@, ..pre@ }));
        }
        proof {
            proofs::lemma_retabled(before, mid, pre@, p);
            assert forall|h: nat|
                frame <= h < frame + LARGE_PAGE implies #[trigger] mid.frames@.contains_key(h)
                && mid.frames@[h] is Root by {
                assert(pre@.frames.contains_key(h) && pre@.frames[h] is Root);
            }
        }
        // The frames are the root's alone, so they're shared with the child from then on.
        let mut k: u64 = 0;
        while k < LARGE_PAGE
            invariant
                k <= LARGE_PAGE,
                0 < i < PARTITIONS,
                p == i as nat,
                frame + LARGE_PAGE <= limit,
                mid.live(p),
                self.frames.wf(),
                self.frames.capacity() == mid.frames.capacity(),
                self.children == mid.children,
                self.root == mid.root,
                self.cpus == mid.cpus,
                self.pending == mid.pending,
                self.frames@.dom() == mid.frames@.dom(),
                forall|h: nat|
                    frame <= h < frame + LARGE_PAGE ==> #[trigger] mid.frames@.contains_key(h)
                        && mid.frames@[h] is Root,
                forall|h: nat|
                    #![trigger self.frames@[h]]
                    self.frames@.contains_key(h) ==> self.frames@[h] == if frame <= h < frame + k {
                        FrameState::Shared { child: p }
                    } else {
                        mid.frames@[h]
                    },
            decreases LARGE_PAGE - k,
        {
            let _shared = self.frames.share(frame + k, i as u16);
            k += 1;
        }
        proof {
            proofs::lemma_mapped_large(
                before,
                mid,
                *self,
                pre@,
                p,
                gfn as nat,
                frame as nat,
                rights@,
            );
        }
        (
            Ok(()),
            Ghost(
                State {
                    frames: self.frames@,
                    ..map_large(pre@, p, gfn as nat, frame as nat, rights@)
                },
            ),
        )
    }

    /// One rep of UnmapGpaPages: guest frame `gfn` of child `p`, if it's mapped, is unmapped, and
    /// its frame is the root's alone again; the tables that empty return to the pool. A guest
    /// frame that isn't mapped is skipped. The rep fails if `p` isn't a child, or if the guest
    /// frame is in a large mapping, which nothing splits.
    pub fn unmap_gpa(&mut self, p: u64, gfn: u64, pre: Ghost<State>) -> (r: (
        Result<(), Error>,
        Ghost<State>,
    ))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
            ({
                let rep = Rep::UnmapGpa { partition: p as nat, gfn: gfn as nat, large: false };
                match r.0 {
                    Ok(()) => rep_ok(pre@, rep, Output::None) && pool_moves(
                        rep_effect(pre@, rep, Output::None),
                        r.1@,
                    ),
                    Err(e) => {
                        &&& !rep_valid(pre@, rep)
                        &&& r.1@ == pre@
                        &&& match e {
                            Error::Invalid(Reason::Partition) => !pre@.is_child(p as nat),
                            Error::Invalid(Reason::Parameter) => pre@.is_child(p as nat)
                                && in_large(pre@, p as nat, gfn as nat),
                            _ => false,
                        }
                    },
                }
            }),
    {
        let i = match self.slot(p) {
            Some(i) => i,
            None => return (Err(Error::Invalid(Reason::Partition)), pre),
        };
        if self.child_at(i).space.large_base(gfn).is_some() {
            proof {
                assert(pre@.partitions[p as nat] == self.child_view(p as nat));
            }
            return (Err(Error::Invalid(Reason::Parameter)), pre);
        }
        let ghost before = *self;
        let mut child = self.children[i].take().unwrap();
        let unmapped = child.space.unmap(&mut self.frames, i as u16, gfn);
        let frame = match unmapped {
            Some(frame) => frame,
            None => {
                self.children[i] = Some(child);
                proof {
                    assert(self.children@ =~= before.children@.update(
                        i as int,
                        self.children@[i as int],
                    ));
                    proofs::lemma_skipped(before, *self, pre@, p as nat, gfn as nat);
                }
                return (Ok(()), Ghost(State { frames: self.frames@, ..pre@ }));
            },
        };
        self.children[i] = Some(child);
        let ghost mid = *self;
        proof {
            assert(mid.children@ =~= before.children@.update(i as int, mid.children@[i as int]));
        }
        // The frame was shared with the child alone, so it's the root's alone again.
        let _unshared = self.frames.unshare(frame, i as u16);
        self.pend(i as u16);
        proof {
            proofs::lemma_unmapped(before, mid, *self, pre@, p as nat, gfn as nat, _unshared);
        }
        (Ok(()), Ghost(State { frames: self.frames@, ..unmap(pre@, p as nat, gfn as nat) }))
    }

    /// One rep of ProtectGpaPages: guest frame `gfn` of child `p`, which is mapped and isn't in a
    /// large mapping, gets rights `rights`, which are readable. With `large`, the large mapping
    /// from guest frame `gfn` on gets them, all of its pages at once.
    pub fn protect_gpa(
        &mut self,
        p: u64,
        gfn: u64,
        rights: Rights,
        large: bool,
        pre: Ghost<State>,
    ) -> (r: (Result<(), Error>, Ghost<State>))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
            ({
                let rep = Rep::ProtectGpa {
                    partition: p as nat,
                    gfn: gfn as nat,
                    perms: rights@,
                    large,
                };
                match r.0 {
                    Ok(()) => rep_ok(pre@, rep, Output::None) && r.1@ == rep_effect(
                        pre@,
                        rep,
                        Output::None,
                    ),
                    Err(e) => {
                        &&& !rep_valid(pre@, rep)
                        &&& r.1@ == pre@
                        &&& match e {
                            Error::Invalid(Reason::Partition) => !pre@.is_child(p as nat),
                            Error::Invalid(Reason::Parameter) => pre@.is_child(p as nat),
                            _ => false,
                        }
                    },
                }
            }),
    {
        let i = match self.slot(p) {
            Some(i) => i,
            None => return (Err(Error::Invalid(Reason::Partition)), pre),
        };
        if large {
            return self.protect_large_rep(i, gfn, rights, pre);
        }
        if !rights.read || self.child_at(i).space.lookup(gfn).is_none() || self.child_at(
            i,
        ).space.large_base(gfn).is_some() {
            proof {
                assert(pre@.partitions[p as nat] == self.child_view(p as nat));
            }
            return (Err(Error::Invalid(Reason::Parameter)), pre);
        }
        let ghost before = *self;
        let mut child = self.children[i].take().unwrap();
        child.space.protect(gfn, rights);
        self.children[i] = Some(child);
        let ghost mid = *self;
        proof {
            assert(mid.children@ =~= before.children@.update(i as int, mid.children@[i as int]));
        }
        self.pend(i as u16);
        proof {
            proofs::lemma_protected(before, mid, *self, pre@, p as nat, gfn as nat, rights@);
        }
        (Ok(()), Ghost(protect(pre@, p as nat, gfn as nat, rights@)))
    }

    /// A ProtectGpaPages rep with the large-page flag, for child `p` in slot `i`.
    fn protect_large_rep(&mut self, i: usize, gfn: u64, rights: Rights, pre: Ghost<State>) -> (r: (
        Result<(), Error>,
        Ghost<State>,
    ))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
            old(self).live(i as nat),
        ensures
            final(self).refines_reps(r.1@),
            ({
                let rep = Rep::ProtectGpa {
                    partition: i as nat,
                    gfn: gfn as nat,
                    perms: rights@,
                    large: true,
                };
                match r.0 {
                    Ok(()) => rep_ok(pre@, rep, Output::None) && r.1@ == rep_effect(
                        pre@,
                        rep,
                        Output::None,
                    ),
                    Err(e) => {
                        &&& !rep_valid(pre@, rep)
                        &&& r.1@ == pre@
                        &&& e == Error::Invalid(Reason::Parameter)
                    },
                }
            }),
    {
        let ghost p = i as nat;
        proof {
            assert(pre@.partitions[p] == self.child_view(p));
        }
        let based = match self.child_at(i).space.large_base(gfn) {
            Some(base) => base == gfn,
            None => false,
        };
        if !rights.read || !based {
            proof {
                if pre@.partitions[p].large.contains(gfn as nat) {
                    lemma_large(pre@.aspace(p), gfn as nat);
                }
            }
            return (Err(Error::Invalid(Reason::Parameter)), pre);
        }
        let ghost before = *self;
        let mut child = self.children[i].take().unwrap();
        child.space.protect_large(gfn, rights);
        self.children[i] = Some(child);
        let ghost mid = *self;
        proof {
            assert(mid.children@ =~= before.children@.update(i as int, mid.children@[i as int]));
        }
        self.pend(i as u16);
        proof {
            proofs::lemma_protected_large(before, mid, *self, pre@, p, gfn as nat, rights@);
        }
        (Ok(()), Ghost(protect_large(pre@, p, gfn as nat, rights@)))
    }

    /// One rep of QueryGpaPages: the frame that guest frame `gfn` of partition `p`, the root
    /// included, translates to, and its rights, if it's mapped.
    pub fn query_gpa(&self, p: u64, gfn: u64) -> (r: Result<Option<(u64, Rights)>, Error>)
        requires
            self.wf(),
        ensures
            forall|s: State|
                #![trigger self.refines_reps(s)]
                self.refines_reps(s) && inv(s) ==> {
                    let rep = Rep::QueryGpa { partition: p as nat, gfn: gfn as nat };
                    match r {
                        Ok(m) => rep_valid(s, rep) && rep_output(s, rep) == (Output::Mapping {
                            mapping: match m {
                                Some((frame, rights)) => Some(
                                    Mapping { frame: frame as nat, perms: rights@ },
                                ),
                                None => None,
                            },
                        }),
                        Err(e) => e == Error::Invalid(Reason::Partition) && !rep_valid(s, rep),
                    }
                },
    {
        if p == 0 {
            let table = self.frames.table();
            if gfn >= table.frames() {
                return Ok(None);
            }
            let all = Rights { read: true, write: true, execute: true };
            return match table.owner(gfn) {
                Owner::Root | Owner::Shared { .. } | Owner::Reserved => Ok(Some((gfn, all))),
                Owner::Hv | Owner::Pool { .. } => Ok(None),
            };
        }
        match self.slot(p) {
            Some(i) => Ok(self.child_at(i).space.lookup(gfn)),
            None => Err(Error::Invalid(Reason::Partition)),
        }
    }

    /// Frame `frame` is RAM that the root reaches: its own, or shared with a child. The
    /// dispatcher reads a call's input pages and writes its output pages only in such frames.
    pub fn root_ram(&self, frame: u64) -> (ram: bool)
        requires
            self.wf(),
        ensures
            forall|s: State|
                #![trigger self.refines_reps(s)]
                self.refines_reps(s) ==> (ram == (s.frames.contains_key(frame as nat) && (
                s.frames[frame as nat] is Root || s.frames[frame as nat] is Shared))),
    {
        let table = self.frames.table();
        frame < table.frames() && matches!(table.owner(frame), Owner::Root | Owner::Shared { .. })
    }
}

} // verus!
