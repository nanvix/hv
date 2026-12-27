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
//! frame that a rep returned to the root, before that invalidation. The tables that an unmap
//! unlinked stay quarantined until then, and a rep that takes pool frames carries out the pending
//! invalidation first, so no call reuses a table that a CPU may still walk (T4). Nor does it take
//! a deposited frame that a CPU that runs the root, or an IOTLB, may still reach (`pool_hidden`).

use hv_mm::table::{FrameTable, Owner};

use super::*;
#[cfg(verus_only)]
use crate::ports::spec::{large_base, large_range};
use crate::ports::{LARGE_PAGE, MAX_GFN, Rights, Timeout};
#[cfg(verus_only)]
use hv_shootdown::refinement::old_or_new;
#[cfg(verus_only)]
use hv_shootdown::refinement::proofs::lemma_old_or_new_chain;
#[cfg(verus_only)]
use hv_spec::hypercall::memory::proofs::lemma_large;
#[cfg(verus_only)]
use hv_spec::hypercall::memory::{
    in_large, in_page, map, map_large, max_gfn, protect, protect_large, unmap, unmap_large,
};
#[cfg(verus_only)]
use hv_spec::hypercall::rep::{rep_effect, rep_needs_memory, rep_ok, rep_output, rep_valid};
#[cfg(verus_only)]
use hv_spec::hypercall::{Output, Rep};
#[cfg(verus_only)]
use hv_spec::prim::{Frame, LARGE_PAGE_FRAMES, Mapping};
#[cfg(verus_only)]
use hv_spec::state::FrameState;

#[cfg(verus_keep_ghost)]
pub(super) mod proofs;
#[cfg(test)]
mod tests;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Between calls, the table refines its state between reps too, before the first rep of an
    /// execution.
    pub proof fn lemma_begin_reps(&self, s: State)
        requires
            self.refines(s),
        ensures
            self.refines_reps(s),
    {
    }

    /// Ends the reps of a VMCALL execution, before the call returns: every CPU that runs the
    /// partition whose translations they removed or narrowed flushes it, and acks, and if they
    /// deposited frames, or revealed frames on IOMMUs whose reveals drain, every IOMMU drains,
    /// dropping what it caches of the hidden frames. If an IOMMU doesn't in time, it fails, and hv
    /// must stop: after deposits, DMA to the frames may not have ended, and they're in the pool.
    pub fn end_reps(&mut self) -> (r: Result<(), Timeout>)
        requires
            old(self).wf(),
        ensures
            super::o1::call::kept(*final(self), *old(self)),
            r is Ok ==> forall|s: State|
                #![trigger final(self).refines(s)]
                old(self).refines_reps(s) ==> final(self).refines(s),
            r is Ok ==> !final(self).drain_pending(),
            r is Ok && old(self).drain_pending() ==> final(self).domain().drains() == old(
                self,
            ).domain().drains() + 1,
    {
        let ghost before = *self;
        self.finish_pending();
        let ghost mid = *self;
        if self.root.drain {
            if self.root.iommu.drain().is_err() {
                proof {
                    super::o1::call::lemma_domain_same(mid.root.iommu, self.root.iommu);
                    super::o1::call::lemma_kept_root(mid, *self);
                    super::o1::call::lemma_kept_trans(*self, mid, before);
                }
                return Err(Timeout);
            }
            self.root.drain = false;
        }
        proof {
            super::o1::call::lemma_kept_root(mid, *self);
            super::o1::call::lemma_kept_trans(*self, mid, before);
            assert forall|s: State|
                #![trigger self.refines(s)]
                before.refines_reps(s) implies self.refines(s) by {
                assert(mid.refines_reps(s));
                super::proofs::lemma_caches_kept(mid, *self);
                proofs::lemma_ended(mid, *self, s);
            }
        }
        Ok(())
    }

    /// Carries out the pending invalidation, if any: every CPU that runs its partition flushes
    /// it, and acks. The tables that left that partition's EPT before may then be taken again, and
    /// the root is flushed at its generation.
    pub(super) fn finish_pending(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).frames == old(self).frames,
            final(self).children == old(self).children,
            final(self).root == old(self).root,
            final(self).vps == old(self).vps,
            final(self).pending is None,
            final(self).cpus.last() == old(self).cpus.last(),
            forall|q: nat| #[trigger]
                final(self).cpus.generation(q) == old(self).cpus.generation(q),
            forall|q: nat| !#[trigger] final(self).cpus.pending(q),
            final(self).quarantine@ == match old(self).pending {
                Some(p) => released(old(self).quarantine@, p as nat),
                None => old(self).quarantine@,
            },
            final(self).released@ == match old(self).pending {
                Some(p) => old(self).releasing(p as nat),
                None => old(self).released@,
            },
            final(self).root_flushed() == final(self).generation(ROOT),
            super::o1::call::kept(*final(self), *old(self)),
            forall|s: State|
                #![trigger final(self).refines_reps(s)]
                old(self).refines_reps(s) ==> final(self).refines_reps(s),
    {
        let ghost before = *self;
        if let Some(p) = self.pending {
            self.released = Ghost(self.releasing(p as nat));
            self.cpus.wait(p);
            self.pending = None;
            self.quarantine = Ghost(released(self.quarantine@, p as nat));
        }
        self.root_flushed = Ghost(self.generation(ROOT));
        proof {
            super::o1::call::lemma_kept_root(before, *self);
            assert forall|s: State|
                #![trigger self.refines_reps(s)]
                before.refines_reps(s) implies self.refines_reps(s) by {
                super::proofs::lemma_finished(before, *self, s);
            }
        }
    }

    /// Gives partition `p`, the root or a child, the next generation, after a rep removed or
    /// narrowed one of its translations, and leaves its invalidation pending, after carrying out
    /// the one that another partition left, if any, which releases that partition's quarantined
    /// frames. Unless `p` is the root, the root is then flushed at its generation.
    pub(super) fn pend(&mut self, p: u16)
        requires
            old(self).cpus.generation(p as nat) is Some,
            forall|q: nat| #[trigger] old(self).cpus.pending(q) == pends(old(self).pending, q),
        ensures
            final(self).frames == old(self).frames,
            final(self).children == old(self).children,
            final(self).root == old(self).root,
            final(self).vps == old(self).vps,
            final(self).tsc_hz == old(self).tsc_hz,
            final(self).apic == old(self).apic,
            final(self).pending == Some(p),
            final(self).cpus.last() == old(self).cpus.last() + 1,
            final(self).cpus.generation(p as nat) == Some(final(self).cpus.last()),
            forall|q: nat|
                q != p ==> #[trigger] final(self).cpus.generation(q) == old(self).cpus.generation(
                    q,
                ),
            forall|q: nat| #[trigger] final(self).cpus.pending(q) == (q == p),
            final(self).quarantine@ == pended(old(self).quarantine@, old(self).pending, p),
            final(self).released@ == match old(self).pending {
                Some(q) => if q != p {
                    old(self).releasing(q as nat)
                } else {
                    old(self).released@
                },
                None => old(self).released@,
            },
            forall|q: PartitionId| #[trigger]
                final(self).released_at(q) == old(self).released_at(q) || old(self).ept_history(
                    q,
                ).len() - 1 <= final(self).released_at(q),
            final(self).history == old(self).history,
            final(self).from == old(self).from,
            final(self).incarnations == old(self).incarnations,
            final(self).root_flushed() == if p == 0 {
                old(self).root_flushed()
            } else {
                final(self).generation(ROOT)
            },
    {
        match self.pending {
            Some(q) if q != p => {
                self.released = Ghost(self.releasing(q as nat));
                self.cpus.wait(q);
                self.quarantine = Ghost(released(self.quarantine@, q as nat));
            },
            _ => {},
        }
        self.root_flushed = Ghost(
            if p == 0 {
                self.root_flushed@
            } else {
                self.generation(ROOT)
            },
        );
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
            super::o1::call::kept(*final(self), *old(self)),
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
                        &&& reason == spec::map_reason(
                            pre@.is_child(p as nat),
                            pre@.aspace(p as nat),
                            pre@.frames,
                            spec::run_pages(pre@),
                            gfn as nat,
                            frame as nat,
                            rights@,
                            large,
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
        proof {
            super::proofs::lemma_run_pages(*self, pre@);
        }
        if self.vps.in_run_page(frame) {
            proof {
                assert(pre@.in_run_page(frame as nat));
            }
            return (Err(Error::Invalid(Reason::InUse)), pre);
        }
        proof {
            assert(!pre@.in_run_page(frame as nat));
        }
        // The rep may take pool frames, so the pending invalidation, if any, is done first: no
        // table that a CPU may still walk is taken, and no deposited frame that a CPU that runs
        // the root may still reach.
        let ghost start = *self;
        self.finish_pending();
        // Nor one that an IOTLB may still cache: while a drain is pending, the rep takes none and
        // fails, as hv-spec allows a map rep to. hv's dispatcher never gets here, since an
        // execution's reps are of one call, and end_reps drains before any later call; the check
        // keeps "no take before the drain" the table's own (`pool_hidden`).
        if self.root.drain {
            return (Err(Error::InsufficientMemory), pre);
        }
        let ghost before = *self;
        proof {
            assert(before.refines_reps(pre@));
            super::proofs::lemma_none_quarantined(before);
        }
        let used = stats::used(&self.frames);
        let mut child = self.children[i].take().unwrap();
        let mapped = child.space.map(&mut self.frames, i as u16, gfn, frame, rights);
        child.tables = stats::retable(child.tables, stats::used(&self.frames), used);
        if mapped.is_ok() {
            child.mapped = stats::adjust(child.mapped, 1, 0);
        }
        proof {
            stats::proofs::lemma_counted_slot(before, p as nat);
            stats::proofs::lemma_counted_map(
                before.child(p as nat),
                child,
                before.frames@,
                self.frames@,
                p as nat,
                gfn as nat,
                Mapping { frame: frame as nat, perms: rights@ },
                hv_mm::frames::spec::used(self.frames@).len(),
                used as nat,
                mapped is Ok,
            );
        }
        self.children[i] = Some(child);
        // A map keeps the child's generation, which now holds the grown address space.
        self.history = Ghost(
            self.history@.insert(
                (p as nat, self.generation(p as nat)),
                self.child(p as nat).space.view(),
            ),
        );
        let ghost mid = *self;
        proof {
            assert(mid.children@ =~= before.children@.update(i as int, mid.children@[i as int]));
            stats::proofs::lemma_counted_update(
                before.children@,
                i as int,
                mid.children@[i as int],
            );
            // A map unlinks no table, so nothing joins the quarantine.
            assert(before.child(p as nat).space.tables() <= mid.child(p as nat).space.tables());
            super::proofs::lemma_quarantine_kept(before, mid);
            assert(before.child(p as nat).space.view().submap_of(mid.child(p as nat).space.view()));
            super::coverage::lemma_covers_grow(before, mid, p as nat);
            super::pool_side::lemma_taken(before, mid, pre@);
            super::o1::table::lemma_discs_child(before, mid, p as nat);
            super::o1::release::lemma_unreached_none(mid);
            super::o1::drops::lemma_drops_map(before, mid, p as nat);
        }
        if mapped.is_err() {
            proof {
                proofs::lemma_pool_only(before, mid, pre@, p as nat);
                super::o1::call::lemma_kept_child(before, mid, p as nat);
                super::o1::call::lemma_kept_trans(mid, before, start);
            }
            return (Err(Error::InsufficientMemory), Ghost(State { frames: self.frames@, ..pre@ }));
        }
        // The frame is the root's alone, so it's shared with the child from then on.

        let _shared = self.frames.share(frame, i as u16);
        proof {
            super::proofs::lemma_caches_kept(mid, *self);
            super::o1::call::lemma_kept_child(before, *self, p as nat);
            super::o1::call::lemma_kept_trans(*self, before, start);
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
    #[verifier::spinoff_prover]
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
            super::o1::call::kept(*final(self), *old(self)),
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
                        &&& reason == spec::map_reason(
                            pre@.is_child(p),
                            pre@.aspace(p),
                            pre@.frames,
                            spec::run_pages(pre@),
                            g,
                            f,
                            rights@,
                            true,
                        )
                    },
                }
            }),
    {
        let ghost p = i as nat;
        let ghost start = *self;
        proof {
            assert(pre@.partitions[p] == self.child_view(p));
            super::proofs::lemma_run_pages(*self, pre@);
        }
        if !rights.read || !gfn.is_multiple_of(LARGE_PAGE) || !frame.is_multiple_of(LARGE_PAGE)
            || gfn >= MAX_GFN || MAX_GFN - gfn < LARGE_PAGE {
            proof {
                reveal(spec::large_map_reason);
            }
            return (Err(Error::Invalid(Reason::Parameter)), pre);
        }
        if self.child_at(i).space.maps_any(gfn) {
            proof {
                reveal(spec::large_map_reason);
            }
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
                assert(!pre@.frames.contains_key(h));
                reveal(spec::large_map_reason);
            }
            return (Err(Error::Invalid(Reason::Access)), pre);
        }
        proof {
            assert(spec::large_map_reason(
                pre@.aspace(p),
                pre@.frames,
                spec::run_pages(pre@),
                gfn as nat,
                frame as nat,
                rights@,
            ) == spec::large_frames_reason(pre@.frames, spec::run_pages(pre@), frame as nat, 0))
                by {
                reveal(spec::large_map_reason);
                assert forall|x: Frame|
                    in_page(frame as nat, x) implies #[trigger] pre@.frames.contains_key(x) by {}
            }
        }
        if let Err((reason, _h)) = self.large_frames(table, frame, pre) {
            proof {
                // Frame `_h` of the large page is the first that refuses the map.
                if reason is Access {
                    assert(in_page(frame as nat, _h@) && !root_ram(pre@, _h@));
                } else if pre@.in_run_page(_h@) {
                    assert(in_page(frame as nat, _h@) && pre@.in_run_page(_h@));
                } else {
                    assert(in_page(frame as nat, _h@) && pre@.frames.contains_key(_h@)
                        && pre@.frames[_h@] is Shared);
                }
            }
            return (Err(Error::Invalid(reason)), pre);
        }
        proof {
            // The rep is valid whatever comes next: the large page's frames are the root's alone.
            assert(rep_valid(
                pre@,
                Rep::MapGpa {
                    partition: p,
                    gfn: gfn as nat,
                    frame: frame as nat,
                    perms: rights@,
                    large: true,
                },
            ));
            // Triggered by the frame's place in the page, which a goal over the page's frames
            // states, rather than by one conjunct, which the solver may not consider when it
            // refutes the other one first.
            assert forall|h: Frame| #[trigger]
                in_page(frame as nat, h) implies pre@.frames.contains_key(h)
                && pre@.frames[h] is Root by {
                assert(pre@.frames.contains_key(h));
            }
        }
        // The rep may take pool frames, so the pending invalidation, if any, is done first, and
        // while a drain is pending, it takes none, as `map_gpa` explains.
        self.finish_pending();
        if self.root.drain {
            return (Err(Error::InsufficientMemory), pre);
        }
        let ghost before = *self;
        proof {
            assert(before.refines_reps(pre@));
            super::proofs::lemma_none_quarantined(before);
        }
        let used = stats::used(&self.frames);
        let mut child = self.children[i].take().unwrap();
        let mapped = child.space.map_large(&mut self.frames, i as u16, gfn, frame, rights);
        child.tables = stats::retable(child.tables, stats::used(&self.frames), used);
        child.mapped = stats::adjust(
            child.mapped,
            if mapped.is_ok() {
                LARGE_PAGE
            } else {
                0
            },
            0,
        );
        proof {
            stats::proofs::lemma_counted_slot(before, p);
            stats::proofs::lemma_counted_map_large(
                before.child(p),
                child,
                before.frames@,
                self.frames@,
                p,
                gfn as nat,
                frame as nat,
                rights@,
                hv_mm::frames::spec::used(self.frames@).len(),
                used as nat,
                mapped is Ok,
            );
        }
        self.children[i] = Some(child);
        // A map keeps the child's generation, which now holds the grown address space.
        self.history = Ghost(
            self.history@.insert((p, self.generation(p)), self.child(p).space.view()),
        );
        let ghost mid = *self;
        proof {
            assert(mid.children@ =~= before.children@.update(i as int, mid.children@[i as int]));
            stats::proofs::lemma_counted_update(
                before.children@,
                i as int,
                mid.children@[i as int],
            );
            // A map unlinks no table, so nothing joins the quarantine.
            assert(before.child(p).space.tables() <= mid.child(p).space.tables());
            super::proofs::lemma_quarantine_kept(before, mid);
            assert(before.child(p).space.view().submap_of(mid.child(p).space.view()));
            super::coverage::lemma_covers_grow(before, mid, p);
            super::pool_side::lemma_taken(before, mid, pre@);
            super::o1::table::lemma_discs_child(before, mid, p);
            super::o1::release::lemma_unreached_none(mid);
            super::o1::drops::lemma_drops_map(before, mid, p);
        }
        if mapped.is_err() {
            proof {
                proofs::lemma_pool_only(before, mid, pre@, p);
                super::o1::call::lemma_kept_child(before, mid, p);
                super::o1::call::lemma_kept_trans(mid, before, start);
            }
            return (Err(Error::InsufficientMemory), Ghost(State { frames: self.frames@, ..pre@ }));
        }
        proof {
            proofs::lemma_retabled(before, mid, pre@, p);
            assert forall|h: nat|
                frame <= h < frame + LARGE_PAGE implies #[trigger] mid.frames@.contains_key(h)
                && mid.frames@[h] is Root by {
                assert(in_page(frame as nat, h));
                assert(pre@.frames.contains_key(h));
                assert(pre@.frames[h] is Root);
            }
        }
        // The frames are the root's alone, so they're shared with the child from then on.
        Self::share_large(&mut self.frames, frame, i as u16);
        proof {
            assert((i as u16) as nat == p);
            super::proofs::lemma_caches_kept(mid, *self);
            super::o1::call::lemma_kept_child(before, *self, p);
            super::o1::call::lemma_kept_trans(*self, before, start);
            // The large page's frames were the root's alone in `pre`, as checked above, triggered
            // as there.
            assert forall|h: Frame| #[trigger]
                in_page(frame as nat, h) implies pre@.frames.contains_key(h)
                && pre@.frames[h] is Root by {}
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

    /// Checks the frames of a large map from frame `frame` on, which frame table `table` covers:
    /// each must be the root's alone and in no VP's run page. Else returns the reason that refuses
    /// the map at the first frame that isn't (`spec::large_frames_reason`), and that frame: InUse
    /// if it's shared or in a run page, and Access if it isn't the root's RAM.
    fn large_frames(&self, table: &FrameTable, frame: u64, Ghost(pre): Ghost<State>) -> (r: Result<
        (),
        (Reason, Ghost<Frame>),
    >)
        requires
            self.refines_reps(pre),
            table.wf(),
            table@ == pre.frames,
            frame + LARGE_PAGE <= table.spec_frames(),
            frame + LARGE_PAGE <= u64::MAX,
        ensures
            r is Ok ==> forall|h: Frame|
                in_page(frame as nat, h) ==> #[trigger] pre.frames.contains_key(h)
                    && pre.frames[h] is Root && !pre.in_run_page(h),
            r matches Err((reason, h)) ==> {
                &&& reason == spec::large_frames_reason(
                    pre.frames,
                    spec::run_pages(pre),
                    frame as nat,
                    0,
                )
                &&& in_page(frame as nat, h@)
                &&& pre.frames.contains_key(h@)
                &&& reason is InUse || reason is Access
                &&& reason is InUse ==> pre.frames[h@] is Shared || pre.in_run_page(h@)
                &&& reason is Access ==> !root_ram(pre, h@)
            },
    {
        let mut k: u64 = 0;
        while k < LARGE_PAGE
            invariant
                self.refines_reps(pre),
                table.wf(),
                table@ == pre.frames,
                frame + LARGE_PAGE <= table.spec_frames(),
                frame + LARGE_PAGE <= u64::MAX,
                k <= LARGE_PAGE,
                forall|h: nat|
                    frame <= h < frame + k ==> #[trigger] pre.frames.contains_key(h)
                        && pre.frames[h] is Root && !pre.in_run_page(h),
            decreases LARGE_PAGE - k,
        {
            let h = frame + k;
            proof {
                assert(in_page(frame as nat, h as nat));
                assert(pre.frames.contains_key(h as nat));
                super::proofs::lemma_run_pages(*self, pre);
            }
            let owner = table.owner(h);
            match owner {
                Owner::Root => {
                    proof {
                        assert(pre.frames[h as nat] is Root);
                    }
                },
                Owner::Shared { .. } => {
                    proof {
                        proofs::lemma_large_frames_reason(pre, frame as nat, k as nat);
                    }
                    return Err((Reason::InUse, Ghost(h as nat)));
                },
                _ => {
                    proof {
                        assert(!root_ram(pre, h as nat));
                        proofs::lemma_large_frames_reason(pre, frame as nat, k as nat);
                    }
                    return Err((Reason::Access, Ghost(h as nat)));
                },
            }
            if self.vps.in_run_page(h) {
                proof {
                    assert(pre.in_run_page(h as nat));
                    proofs::lemma_large_frames_reason(pre, frame as nat, k as nat);
                }
                return Err((Reason::InUse, Ghost(h as nat)));
            }
            proof {
                assert(!pre.in_run_page(h as nat));
            }
            let ghost k0 = k;
            k += 1;
            proof {
                assert(k == k0 + 1);
                assert forall|x: nat|
                    frame <= x < frame + k implies #[trigger] pre.frames.contains_key(x)
                    && pre.frames[x] is Root && !pre.in_run_page(x) by {
                    if x == frame + k0 {
                        assert(x == h as nat);
                        assert(pre.frames[h as nat] is Root);
                    }
                }
            }
        }
        proof {
            assert forall|h: Frame|
                in_page(frame as nat, h) implies #[trigger] pre.frames.contains_key(h)
                && pre.frames[h] is Root && !pre.in_run_page(h) by {
                assert(frame <= h < frame + LARGE_PAGE);
            }
        }
        Ok(())
    }

    /// Shares the frames of the large page from frame `frame` on, which are the root's alone, with
    /// child `child`, as a large map of them does: their own loop, apart from `map_large_rep`'s.
    fn share_large(frames: &mut Frames, frame: u64, child: u16)
        requires
            old(frames).wf(),
            0 < child < PARTITIONS,
            frame + LARGE_PAGE <= u64::MAX,
            forall|h: nat|
                frame <= h < frame + LARGE_PAGE ==> #[trigger] old(frames)@.contains_key(h) && old(
                    frames,
                )@[h] is Root,
        ensures
            final(frames).wf(),
            final(frames).capacity() == old(frames).capacity(),
            final(frames)@.dom() == old(frames)@.dom(),
            forall|h: nat|
                #![trigger final(frames)@[h]]
                final(frames)@.contains_key(h) ==> final(frames)@[h] == if frame <= h < frame
                    + LARGE_PAGE {
                    FrameState::Shared { child: child as nat }
                } else {
                    old(frames)@[h]
                },
    {
        let mut k: u64 = 0;
        while k < LARGE_PAGE
            invariant
                k <= LARGE_PAGE,
                0 < child < PARTITIONS,
                frame + LARGE_PAGE <= u64::MAX,
                frames.wf(),
                frames.capacity() == old(frames).capacity(),
                frames@.dom() == old(frames)@.dom(),
                forall|h: nat|
                    frame <= h < frame + LARGE_PAGE ==> #[trigger] old(frames)@.contains_key(h)
                        && old(frames)@[h] is Root,
                forall|h: nat|
                    #![trigger frames@[h]]
                    frames@.contains_key(h) ==> frames@[h] == if frame <= h < frame + k {
                        FrameState::Shared { child: child as nat }
                    } else {
                        old(frames)@[h]
                    },
            decreases LARGE_PAGE - k,
        {
            let _shared = frames.share(frame + k, child);
            k += 1;
        }
    }

    /// One rep of UnmapGpaPages: guest frame `gfn` of child `p`, if it's mapped, is unmapped, and
    /// its frame is the root's alone again; the tables that empty return to the pool. A guest
    /// frame that isn't mapped is skipped. The rep fails if `p` isn't a child, or if the guest
    /// frame is in a large mapping, which nothing splits. With `large`, the rep clears the
    /// 512-aligned large page from guest frame `gfn` on, however it was mapped: one large mapping,
    /// or 4 KiB ones, at most 512 of them. It skips a page that maps nothing, and fails only if
    /// `gfn` isn't aligned.
    pub fn unmap_gpa(&mut self, p: u64, gfn: u64, large: bool, pre: Ghost<State>) -> (r: (
        Result<(), Error>,
        Ghost<State>,
    ))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
            super::o1::call::kept(*final(self), *old(self)),
            ({
                let rep = Rep::UnmapGpa { partition: p as nat, gfn: gfn as nat, large };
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
                            Error::Invalid(Reason::Parameter) => {
                                &&& pre@.is_child(p as nat)
                                &&& if large {
                                    gfn as nat % LARGE_PAGE_FRAMES != 0
                                } else {
                                    in_large(pre@, p as nat, gfn as nat)
                                }
                            },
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
            return self.unmap_large_rep(i, gfn, pre);
        }
        if self.child_at(i).space.large_base(gfn).is_some() {
            proof {
                assert(pre@.partitions[p as nat] == self.child_view(p as nat));
            }
            return (Err(Error::Invalid(Reason::Parameter)), pre);
        }
        let ghost before = *self;
        let used = stats::used(&self.frames);
        let mut child = self.children[i].take().unwrap();
        let unmapped = child.space.unmap(&mut self.frames, i as u16, gfn);
        let frame = match unmapped {
            Some(frame) => frame,
            None => {
                proof {
                    stats::proofs::lemma_counted_slot(before, p as nat);
                    stats::proofs::lemma_counted_unmap(
                        before.child(p as nat),
                        child,
                        before.frames@,
                        self.frames@,
                        p as nat,
                        gfn as nat,
                        hv_mm::frames::spec::used(self.frames@).len(),
                        used as nat,
                        false,
                    );
                }
                self.children[i] = Some(child);
                // It unmapped nothing, so the child keeps its generation and address space.
                self.history = Ghost(
                    self.history@.insert(
                        (p as nat, self.generation(p as nat)),
                        self.child(p as nat).space.view(),
                    ),
                );
                proof {
                    assert(self.children@ =~= before.children@.update(
                        i as int,
                        self.children@[i as int],
                    ));
                    stats::proofs::lemma_counted_update(
                        before.children@,
                        i as int,
                        self.children@[i as int],
                    );
                    // It unlinked no table, so the quarantine stays as it was.
                    assert(self.frames@ =~= before.frames@);
                    super::proofs::lemma_quarantine_kept(before, *self);
                    assert(self.child(p as nat).space.view() =~= before.child(
                        p as nat,
                    ).space.view());
                    super::coverage::lemma_covers_grow(before, *self, p as nat);
                    super::pool_side::lemma_hidden_kept(before, *self);
                    super::o1::table::lemma_discs_child(before, *self, p as nat);
                    super::o1::release::lemma_unreached_child(before, *self, p as nat);
                    super::o1::drops::lemma_drops_child(before, *self, p as nat);
                    proofs::lemma_skipped(before, *self, pre@, p as nat, gfn as nat);
                    super::o1::call::lemma_kept_child(before, *self, p as nat);
                }
                return (Ok(()), Ghost(State { frames: self.frames@, ..pre@ }));
            },
        };
        child.tables = stats::retable(child.tables, stats::used(&self.frames), used);
        child.mapped = stats::adjust(child.mapped, 0, 1);
        proof {
            stats::proofs::lemma_counted_slot(before, p as nat);
            stats::proofs::lemma_counted_unmap(
                before.child(p as nat),
                child,
                before.frames@,
                self.frames@,
                p as nat,
                gfn as nat,
                hv_mm::frames::spec::used(self.frames@).len(),
                used as nat,
                true,
            );
        }
        self.children[i] = Some(child);
        // The tables that the unmap unlinked wait for its invalidation before any call takes them.
        self.quarantine = Ghost(
            unlink(
                self.quarantine@,
                p as nat,
                before.child(p as nat).space.tables(),
                self.child(p as nat).space.tables(),
            ),
        );
        let ghost mid = *self;
        proof {
            assert(mid.children@ =~= before.children@.update(i as int, mid.children@[i as int]));
            stats::proofs::lemma_counted_update(
                before.children@,
                i as int,
                mid.children@[i as int],
            );
        }
        // The frame was shared with the child alone, so it's the root's alone again.
        let _unshared = self.frames.unshare(frame, i as u16);
        let ghost unshared = *self;
        self.pend(i as u16);
        // The next generation holds the shrunk address space, and starts at the current memory.
        self.history = Ghost(
            self.history@.insert(
                (p as nat, self.generation(p as nat)),
                self.child(p as nat).space.view(),
            ),
        );
        self.from = Ghost(
            started(
                self.from@,
                p as nat,
                before.generation(p as nat) + 1,
                self.generation(p as nat),
                (self.child(p as nat).space.memories().len() - 1) as nat,
            ),
        );
        proof {
            let from = before.child(p as nat).space.tables();
            let to = mid.child(p as nat).space.tables();
            assert(pool_of(before.frames@, p as nat) == from + before.vps.metadata(p as nat));
            assert forall|f: Frame| #[trigger]
                before.quarantine@.contains_key(f) implies unshared.frames@.contains_key(f)
                && unshared.frames@[f] == before.frames@[f] by {
                if from.contains(f) {
                    assert(pool_of(before.frames@, p as nat).contains(f));
                }
                assert(mid.frames@[f] == before.frames@[f]);
            }
            assert forall|f: Frame|
                from.contains(f) && !to.contains(f) implies unshared.frames@.contains_key(f)
                && #[trigger] unshared.frames@[f] == (FrameState::HvPool { user: None }) by {
                assert(pool_of(before.frames@, p as nat).contains(f));
                assert(mid.frames@[f] == (FrameState::HvPool { user: None }));
            }
            super::proofs::lemma_unlinked(before, unshared.frames@, p as nat, from, to);
            super::proofs::lemma_pended(mid.quarantine@, mid.pending, i as u16, *self);
            proofs::lemma_newer(before, pre@, p as nat);
            super::coverage::lemma_covers_bump(before, *self, p as nat);
            super::pool_side::lemma_hidden_kept(before, *self);
            super::o1::table::lemma_discs_child(before, *self, p as nat);
            super::o1::release::lemma_unreached_child(before, *self, p as nat);
            super::o1::drops::lemma_drops_child(before, mid, p as nat);
            super::o1::drops::lemma_drops_kept(mid, unshared);
            super::o1::drops::lemma_drops_pended(unshared, *self, i as u16);
            proofs::lemma_unmapped(before, mid, *self, pre@, p as nat, gfn as nat, _unshared);
            super::o1::call::lemma_kept_child(before, *self, p as nat);
        }
        (Ok(()), Ghost(State { frames: self.frames@, ..unmap(pre@, p as nat, gfn as nat) }))
    }

    /// An UnmapGpaPages rep with the large-page flag, for child `p` in slot `i`.
    fn unmap_large_rep(&mut self, i: usize, gfn: u64, pre: Ghost<State>) -> (r: (
        Result<(), Error>,
        Ghost<State>,
    ))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
            old(self).live(i as nat),
        ensures
            final(self).refines_reps(r.1@),
            super::o1::call::kept(*final(self), *old(self)),
            ({
                let rep = Rep::UnmapGpa { partition: i as nat, gfn: gfn as nat, large: true };
                match r.0 {
                    Ok(()) => rep_ok(pre@, rep, Output::None) && pool_moves(
                        rep_effect(pre@, rep, Output::None),
                        r.1@,
                    ),
                    Err(e) => {
                        &&& !rep_valid(pre@, rep)
                        &&& r.1@ == pre@
                        &&& e == Error::Invalid(Reason::Parameter)
                        &&& gfn as nat % LARGE_PAGE_FRAMES != 0
                    },
                }
            }),
    {
        let ghost p = i as nat;
        let ghost g = gfn as nat;
        proof {
            assert(pre@.partitions[p] == self.child_view(p));
        }
        if !gfn.is_multiple_of(LARGE_PAGE) {
            return (Err(Error::Invalid(Reason::Parameter)), pre);
        }
        if !self.child_at(i).space.maps_any(gfn) {
            proof {
                proofs::lemma_maps_none(*self, pre@, p, g);
            }
            return (Ok(()), pre);
        }
        proof {
            proofs::lemma_unmap_facts(*self, pre@, p, g);
        }
        // The frames' limit bounds the large mapping's frames, so the loop below can't overflow.
        let _limit = self.frames.table().frames();
        let used = stats::used(&self.frames);
        let ghost before = *self;
        let ghost v0 = before.child(p).space.view();
        let ghost m0 = before.child(p).space.memories();
        let ghost h0 = before.child(p).space.history();
        let ghost t0 = before.child(p).space.tables();
        let ghost f0 = before.frames@;
        let mut child = self.children[i].take().unwrap();
        let ghost mut freed: Set<Frame> = Set::empty();
        proof {
            stats::proofs::lemma_counted_slot(before, p);
            stats::proofs::lemma_counts(before.child(p));
        }
        if child.space.large_base(gfn).is_some() {
            // One large mapping covers the page: its 512 frames go back to the root.
            proof {
                assert(large_base(g) == g);
                proofs::lemma_large_unmapped_len(before, pre@, p, g);
            }
            let first = child.space.unmap_large(&mut self.frames, i as u16, gfn).unwrap();
            child.mapped = stats::adjust(child.mapped, 0, LARGE_PAGE);
            proof {
                assert(child.mapped as int == child.space.view().len());
            }
            let ghost f1 = self.frames@;
            proof {
                proofs::lemma_large_frames(
                    before,
                    pre@,
                    p,
                    g,
                    first as nat,
                    f1,
                    child.space.tables(),
                    _limit as nat,
                );
            }
            let mut k: u64 = 0;
            while k < LARGE_PAGE
                invariant
                    k <= LARGE_PAGE,
                    0 < i < PARTITIONS,
                    p == i as nat,
                    first + LARGE_PAGE <= _limit,
                    self.frames.wf(),
                    self.frames.capacity() == before.frames.capacity(),
                    self.frames@.dom() == f1.dom(),
                    forall|h: nat|
                        first <= h < first + LARGE_PAGE ==> #[trigger] f1.contains_key(h) && f1[h]
                            == (FrameState::Shared { child: p }),
                    forall|h: nat|
                        #![trigger self.frames@[h]]
                        self.frames@.contains_key(h) ==> self.frames@[h] == if first <= h < first
                            + k {
                            FrameState::Root
                        } else {
                            f1[h]
                        },
                decreases LARGE_PAGE - k,
            {
                let _unshared = self.frames.unshare(first + k, i as u16);
                k += 1;
            }
            proof {
                freed = Set::range(first as nat, first as nat + LARGE_PAGE_FRAMES);
                proofs::lemma_large_freed(before, pre@, p, g, first as nat, freed);
                assert forall|h: nat| #[trigger]
                    self.frames@.contains_key(h) implies self.frames@[h] == if freed.contains(h) {
                    FrameState::Root
                } else if t0.contains(h) && !child.space.tables().contains(h) {
                    FrameState::HvPool { user: None }
                } else {
                    f0[h]
                } by {
                    assert(f1.contains_key(h));
                }
                assert forall|h: Frame| #[trigger] freed.contains(h) implies f0.contains_key(h)
                    && f0[h] == (FrameState::Shared { child: p }) by {
                    assert(f1[h] == (FrameState::Shared { child: p }));
                }
            }
        } else {
            // 4 KiB mappings, if any: each of the 512 guest frames is unmapped on its own.
            proof {
                assert(large_base(g) == g);
            }
            let mut k: u64 = 0;
            while k < LARGE_PAGE
                invariant
                    k <= LARGE_PAGE,
                    0 < i < PARTITIONS,
                    p == i as nat,
                    g == gfn as nat,
                    g % LARGE_PAGE_FRAMES == 0,
                    gfn as nat + LARGE_PAGE_FRAMES <= u64::MAX + 1,
                    child.space.wf(),
                    child.space.large() == before.child(p).space.large(),
                    !child.space.large().contains(g),
                    child.space.view() == v0.remove_keys(Set::range(g, (g + k) as nat)),
                    k == 0 ==> child.space.memories() == m0,
                    0 < k ==> old_or_new(m0, child.space.memories(), v0, child.space.view()),
                    child.mapped as int == child.space.view().len(),
                    child.space.root_table() == before.child(p).space.root_table(),
                    child.space.max_phys() == before.child(p).space.max_phys(),
                    k == 0 ==> child.space.history() == h0,
                    0 < k ==> super::o1::table::extends::<A::F>(
                        h0,
                        child.space.history(),
                        (child.space.root_table() * 4096) as u64,
                        2,
                        child.space.max_phys(),
                    ),
                    0 < k ==> hv_paging::table::spec::shrinking(
                        child.space.history(),
                        h0.len() - 1,
                    ),
                    child.space.tables() <= t0,
                    t0 <= pool_of(f0, p),
                    self.frames.wf(),
                    self.frames.capacity() == before.frames.capacity(),
                    self.frames@.dom() == f0.dom(),
                    forall|x: nat|
                        #![trigger v0.contains_key(x)]
                        v0.contains_key(x) ==> f0.contains_key(v0[x].frame) && f0[v0[x].frame] == (
                        FrameState::Shared { child: p }),
                    forall|h: nat| #[trigger]
                        freed.contains(h) ==> f0.contains_key(h) && f0[h] == (FrameState::Shared {
                            child: p,
                        }),
                    forall|x: nat|
                        #![trigger v0.contains_key(x)]
                        g <= x < g + k && v0.contains_key(x) ==> freed.contains(v0[x].frame),
                    forall|h: nat| #[trigger]
                        freed.contains(h) ==> exists|x: nat|
                            #![trigger v0.contains_key(x)]
                            g <= x < g + k && v0.contains_key(x) && v0[x].frame == h,
                    forall|h: nat|
                        #![trigger self.frames@[h]]
                        self.frames@.contains_key(h) ==> self.frames@[h] == if freed.contains(h) {
                            FrameState::Root
                        } else if t0.contains(h) && !child.space.tables().contains(h) {
                            FrameState::HvPool { user: None }
                        } else {
                            f0[h]
                        },
                decreases LARGE_PAGE - k,
            {
                let x = gfn + k;
                let ghost frames_k = self.frames@;
                let ghost tables_k = child.space.tables();
                let ghost view_k = child.space.view();
                let ghost mems_k = child.space.memories();
                let ghost hist_k = child.space.history();
                let ghost freed_k = freed;
                proof {
                    let kk = k as nat;
                    assert((g + kk) % 512 == kk) by (nonlinear_arith)
                        requires
                            g % 512 == 0,
                            kk < 512,
                    ;
                    assert(large_base(x as nat) == g);
                    assert(!Set::range(g, (g + k) as nat).contains(x as nat));
                }
                let unmapped = child.space.unmap(&mut self.frames, i as u16, x);
                let ghost frames_u = self.frames@;
                proof {
                    // The memories that the unmaps wrote translate as the address space did
                    // before them, or as it does now, since it only shrinks.
                    if k == 0 {
                        assert(view_k =~= v0);
                    } else {
                        assert(view_k.submap_of(v0));
                        lemma_old_or_new_chain(
                            m0,
                            mems_k,
                            child.space.memories(),
                            v0,
                            view_k,
                            child.space.view(),
                        );
                        super::o1::table::lemma_extends::<A::F>(
                            h0,
                            hist_k,
                            child.space.history(),
                            (child.space.root_table() * 4096) as u64,
                            2,
                            child.space.max_phys(),
                        );
                        hv_paging::table::proofs::lemma_shrinking_concat(
                            hist_k,
                            h0.len() - 1,
                            child.space.history(),
                        );
                    }
                    vstd::set::lemma_set_remove_len(view_k.dom(), x as nat);
                    assert(child.space.view().dom() == view_k.dom().remove(x as nat));
                }
                if let Some(frame) = unmapped {
                    child.mapped = stats::adjust(child.mapped, 0, 1);
                    proof {
                        assert(v0.contains_key(x as nat) && v0[x as nat].frame == frame as nat);
                        assert(!t0.contains(frame as nat));
                        assert(frames_u[frame as nat] == frames_k[frame as nat]);
                    }
                    let _unshared = self.frames.unshare(frame, i as u16);
                    proof {
                        freed = freed.insert(frame as nat);
                        assert forall|h: nat|
                            #![trigger self.frames@[h]]
                            self.frames@.contains_key(h) implies self.frames@[h]
                            == if freed.contains(h) {
                            FrameState::Root
                        } else if t0.contains(h) && !child.space.tables().contains(h) {
                            FrameState::HvPool { user: None }
                        } else {
                            f0[h]
                        } by {
                            assert(frames_u.contains_key(h) && frames_k.contains_key(h));
                            if t0.contains(h) {
                                assert(pool_of(f0, p).contains(h));
                            }
                        }
                        assert forall|h: nat| #[trigger] freed.contains(h) implies exists|y: nat|
                            #![trigger v0.contains_key(y)]
                            g <= y < g + k + 1 && v0.contains_key(y) && v0[y].frame == h by {
                            if h != frame as nat {
                                let y = choose|y: nat|
                                    #![trigger v0.contains_key(y)]
                                    g <= y < g + k && v0.contains_key(y) && v0[y].frame == h;
                                assert(g <= y < g + k + 1 && v0.contains_key(y));
                            } else {
                                assert(g <= x < g + k + 1 && v0.contains_key(x as nat));
                            }
                        }
                    }
                } else {
                    proof {
                        assert(!v0.contains_key(x as nat));
                        assert forall|h: nat|
                            #![trigger self.frames@[h]]
                            self.frames@.contains_key(h) implies self.frames@[h]
                            == if freed.contains(h) {
                            FrameState::Root
                        } else if t0.contains(h) && !child.space.tables().contains(h) {
                            FrameState::HvPool { user: None }
                        } else {
                            f0[h]
                        } by {
                            assert(frames_k.contains_key(h));
                            if t0.contains(h) {
                                assert(pool_of(f0, p).contains(h));
                            }
                        }
                        assert forall|h: nat| #[trigger] freed.contains(h) implies exists|y: nat|
                            #![trigger v0.contains_key(y)]
                            g <= y < g + k + 1 && v0.contains_key(y) && v0[y].frame == h by {
                            let y = choose|y: nat|
                                #![trigger v0.contains_key(y)]
                                g <= y < g + k && v0.contains_key(y) && v0[y].frame == h;
                            assert(g <= y < g + k + 1 && v0.contains_key(y));
                        }
                    }
                }
                proof {
                    assert(child.space.view() =~= v0.remove_keys(
                        Set::range(g, (g + k + 1) as nat),
                    ));
                }
                k += 1;
            }
            proof {
                assert(child.space.large() =~= before.child(p).space.large().remove(g));
                assert(Set::range(g, (g + LARGE_PAGE_FRAMES) as nat) =~= large_range(g));
            }
        }
        child.tables = stats::retable(child.tables, stats::used(&self.frames), used);
        proof {
            assert(child.space.view() == v0.remove_keys(large_range(g)));
            assert(t0 <= pool_of(f0, p)) by {
                assert(pool_of(f0, p) == t0 + before.vps.metadata(p));
            }
            stats::proofs::lemma_counted_unmap_large(
                before.child(p),
                child,
                f0,
                self.frames@,
                p,
                g,
                freed,
                hv_mm::frames::spec::used(self.frames@).len(),
                used as nat,
            );
        }
        self.children[i] = Some(child);
        // The tables that the reps unlinked wait for their invalidation before any call takes them.
        self.quarantine = Ghost(unlink(self.quarantine@, p, t0, self.child(p).space.tables()));
        let ghost mid = *self;
        proof {
            assert(mid.children@ =~= before.children@.update(i as int, mid.children@[i as int]));
            stats::proofs::lemma_counted_update(
                before.children@,
                i as int,
                mid.children@[i as int],
            );
            let t1 = mid.child(p).space.tables();
            assert(pool_of(f0, p) == t0 + before.vps.metadata(p));
            assert forall|f: Frame| #[trigger]
                before.quarantine@.contains_key(f) implies mid.frames@.contains_key(f)
                && mid.frames@[f] == f0[f] by {
                if t0.contains(f) {
                    assert(pool_of(f0, p).contains(f));
                }
                if freed.contains(f) {
                    assert(f0[f] == (FrameState::Shared { child: p }));
                }
            }
            assert forall|f: Frame|
                t0.contains(f) && !t1.contains(f) implies mid.frames@.contains_key(f)
                && #[trigger] mid.frames@[f] == (FrameState::HvPool { user: None }) by {
                assert(pool_of(f0, p).contains(f));
                if freed.contains(f) {
                    assert(f0[f] == (FrameState::Shared { child: p }));
                }
            }
            super::proofs::lemma_unlinked(before, mid.frames@, p, t0, t1);
        }
        self.pend(i as u16);
        // The next generation holds the shrunk address space, and starts at the current memory.
        self.history = Ghost(
            self.history@.insert((p, self.generation(p)), self.child(p).space.view()),
        );
        self.from = Ghost(
            started(
                self.from@,
                p,
                before.generation(p) + 1,
                self.generation(p),
                (self.child(p).space.memories().len() - 1) as nat,
            ),
        );
        proof {
            super::proofs::lemma_pended(mid.quarantine@, mid.pending, i as u16, *self);
            proofs::lemma_newer(before, pre@, p);
            super::coverage::lemma_covers_bump(before, *self, p);
            super::pool_side::lemma_hidden_kept(before, *self);
            super::o1::table::lemma_discs_child(before, *self, p);
            super::o1::release::lemma_unreached_child(before, *self, p);
            super::o1::drops::lemma_drops_child(before, mid, p);
            super::o1::drops::lemma_drops_pended(mid, *self, i as u16);
            proofs::lemma_unmapped_large(before, mid, *self, pre@, p, g, freed);
            super::o1::call::lemma_kept_child(before, *self, p);
        }
        (Ok(()), Ghost(State { frames: self.frames@, ..unmap_large(pre@, p, g) }))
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
            super::o1::call::kept(*final(self), *old(self)),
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
        proof {
            assert(child.space.view().dom() =~= before.child(p as nat).space.view().dom());
            stats::proofs::lemma_counted_slot(before, p as nat);
            stats::proofs::lemma_counted_kept(before.child(p as nat), child);
        }
        self.children[i] = Some(child);
        let ghost mid = *self;
        proof {
            assert(mid.children@ =~= before.children@.update(i as int, mid.children@[i as int]));
            stats::proofs::lemma_counted_update(
                before.children@,
                i as int,
                mid.children@[i as int],
            );
        }
        self.pend(i as u16);
        // The next generation holds the narrowed address space, and starts at the current memory.
        self.history = Ghost(
            self.history@.insert(
                (p as nat, self.generation(p as nat)),
                self.child(p as nat).space.view(),
            ),
        );
        self.from = Ghost(
            started(
                self.from@,
                p as nat,
                before.generation(p as nat) + 1,
                self.generation(p as nat),
                (self.child(p as nat).space.memories().len() - 1) as nat,
            ),
        );
        proof {
            super::proofs::lemma_pended(mid.quarantine@, mid.pending, i as u16, *self);
            proofs::lemma_newer(before, pre@, p as nat);
            super::coverage::lemma_covers_bump(before, *self, p as nat);
            super::pool_side::lemma_hidden_kept(before, *self);
            super::o1::table::lemma_discs_child(before, *self, p as nat);
            super::o1::release::lemma_unreached_child(before, *self, p as nat);
            super::o1::drops::lemma_drops_child(before, mid, p as nat);
            super::o1::drops::lemma_drops_pended(mid, *self, i as u16);
            proofs::lemma_protected(before, mid, *self, pre@, p as nat, gfn as nat, rights@);
            super::o1::call::lemma_kept_child(before, *self, p as nat);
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
            super::o1::call::kept(*final(self), *old(self)),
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
        proof {
            proofs::lemma_large_kept(before, pre@, p, gfn as nat, rights@, child.space.view());
            stats::proofs::lemma_counted_slot(before, p);
            stats::proofs::lemma_counted_kept(before.child(p), child);
        }
        self.children[i] = Some(child);
        let ghost mid = *self;
        proof {
            assert(mid.children@ =~= before.children@.update(i as int, mid.children@[i as int]));
            stats::proofs::lemma_counted_update(
                before.children@,
                i as int,
                mid.children@[i as int],
            );
        }
        self.pend(i as u16);
        // The next generation holds the narrowed address space, and starts at the current memory.
        self.history = Ghost(
            self.history@.insert((p, self.generation(p)), self.child(p).space.view()),
        );
        self.from = Ghost(
            started(
                self.from@,
                p,
                before.generation(p) + 1,
                self.generation(p),
                (self.child(p).space.memories().len() - 1) as nat,
            ),
        );
        proof {
            super::proofs::lemma_pended(mid.quarantine@, mid.pending, i as u16, *self);
            proofs::lemma_newer(before, pre@, p);
            super::coverage::lemma_covers_bump(before, *self, p);
            super::pool_side::lemma_hidden_kept(before, *self);
            super::o1::table::lemma_discs_child(before, *self, p);
            super::o1::release::lemma_unreached_child(before, *self, p);
            super::o1::drops::lemma_drops_child(before, mid, p);
            super::o1::drops::lemma_drops_pended(mid, *self, i as u16);
            proofs::lemma_protected_large(before, mid, *self, pre@, p, gfn as nat, rights@);
            super::o1::call::lemma_kept_child(before, *self, p);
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
            return Ok(self.root.ept.translate(gfn));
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
