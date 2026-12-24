// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The pool calls (§4.5, §4.8), one rep at a time: the root deposits frames into hv's pool for
//! its children's metadata, and withdraws the free ones.
//!
//! A pool frame is out of the root's reach, and its devices': the root's EPT and its identity
//! device domain hide it. A deposit removes translations, so the root gets the next generation,
//! and the reps of a VMCALL execution leave the invalidation of the root, on every CPU that runs
//! it, and the drain of the IOTLBs for `end_reps`; if the drain fails, hv stops. No frame that a
//! rep deposited holds metadata before both are done (`pool_hidden`): a rep that takes pool frames
//! carries out the pending invalidation first, and takes none while a drain is pending.
//! Withdrawing a frame reveals it again, which needs no memory, and adds translations, which needs
//! no invalidation. Where the IOMMUs' reveals drain (`Iommu::REVEAL_DRAINS`), as AMD-Vi's do, a
//! rep that reveals a frame, a withdrawal or a deposit that undoes its hide, leaves a drain for
//! `end_reps` too, which then drains once for the execution.

use hv_mm::table::Owner;

use super::*;
#[cfg(verus_only)]
use hv_shootdown::refinement::proofs::lemma_old_or_new_chain;
#[cfg(verus_only)]
use hv_spec::hypercall::memory::{deposit, withdraw};
#[cfg(verus_only)]
use hv_spec::hypercall::rep::{rep_effect, rep_needs_memory, rep_ok, rep_valid};
#[cfg(verus_only)]
use hv_spec::hypercall::{Output, Rep};
#[cfg(verus_only)]
use hv_spec::prim::Perms;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(test)]
mod tests;

verus! {

/// `new` is identity domain `old` once it revealed frame `f`, as `Iommu::reveal` leaves it.
spec fn revealed<I: Iommu>(old: I, new: I, f: Frame) -> bool {
    &&& new.reserve() == old.reserve()
    &&& new.wf()
    &&& old.kept_by(&new)
    &&& old.written(&new)
    &&& new.drains() == old.drains()
    &&& new.units() == old.units()
    &&& forall|i: nat| i < old.units() ==> #[trigger] new.unit_caps(i) == old.unit_caps(i)
    &&& new.view() == old.view().insert(f, Mapping { frame: f, perms: Perms::dma() })
    &&& new.hidden() == old.hidden().remove(f)
    &&& new.stale() == old.stale().remove(f)
}

impl<E, I: Iommu> Root<E, I> {
    /// Reveals frame `frame`, which the identity domain hid, to the root's devices again. Where the
    /// IOMMUs' reveals drain (`Iommu::REVEAL_DRAINS`), it leaves a drain for `end_reps`, since an
    /// IOMMU may hold the walk that faulted on the frame, and fault a device's DMA to it until
    /// then.
    fn reveal_to_devices(&mut self, frame: u64)
        requires
            old(self).iommu.wf(),
            old(self).iommu.hidden().contains(frame as nat),
        ensures
            final(self).ept == old(self).ept,
            revealed(old(self).iommu, final(self).iommu, frame as nat),
            final(self).drain == (old(self).drain || I::REVEAL_DRAINS),
    {
        self.iommu.reveal(frame);
        if I::REVEAL_DRAINS {
            self.drain = true;
        }
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// One rep of DepositMemory: frame `frame`, the root's RAM, not shared, and no VP's run page,
    /// leaves the root's EPT and identity domain, and joins the pool as a free frame. Hiding the
    /// frame may need a table, so the rep may fail with InsufficientMemory, as it does when the
    /// pool is full, and it then changes nothing.
    pub fn deposit_memory(&mut self, frame: u64, pre: Ghost<State>) -> (r: (
        Result<(), Error>,
        Ghost<State>,
    ))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
            super::o1::call::kept(*final(self), *old(self)),
            old(self).drain_pending() ==> final(self).drain_pending(),
            r.0 is Ok ==> final(self).drain_pending(),
            ({
                let rep = Rep::Deposit { frame: frame as nat };
                let f = frame as nat;
                match r.0 {
                    Ok(()) => rep_ok(pre@, rep, Output::None) && r.1@ == rep_effect(
                        pre@,
                        rep,
                        Output::None,
                    ),
                    Err(Error::InsufficientMemory) => rep_valid(pre@, rep) && rep_needs_memory(rep)
                        && r.1@ == pre@,
                    Err(Error::Invalid(reason)) => {
                        &&& !rep_valid(pre@, rep)
                        &&& r.1@ == pre@
                        &&& match reason {
                            Reason::InUse => (pre@.frames.contains_key(f)
                                && pre@.frames[f] is Shared) || pre@.in_run_page(f),
                            Reason::Access => !(pre@.frames.contains_key(f) && (
                            pre@.frames[f] is Root || pre@.frames[f] is Shared)),
                            _ => false,
                        }
                    },
                }
            }),
    {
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
        let ghost before = *self;
        proof {
            proofs::lemma_identity(before, pre@, frame as nat);
        }
        if self.root.ept.hide(frame).is_err() {
            proof {
                super::proofs::lemma_quarantine_kept(before, *self);
                super::o1::drops::lemma_drops_root(before, *self);
                super::coverage::lemma_covers_root_same(before, *self);
                super::pool_side::lemma_hidden_same(before, *self);
                super::o1::table::lemma_discs_root(before, *self);
                super::o1::release::lemma_unreached_kept(before, *self);
                proofs::lemma_unchanged(before, *self, pre@);
                super::o1::call::lemma_kept_root(before, *self);
            }
            return (Err(Error::InsufficientMemory), pre);
        }
        let ghost hidden = *self;
        if self.root.iommu.hide(frame).is_err() {
            self.root.ept.reveal(frame);
            proof {
                super::o1::drops::lemma_drops_root_twice(before, hidden, *self);
                assert(self.root.ept.view() =~= before.root.ept.view());
                lemma_old_or_new_chain(
                    before.root.ept.memories(),
                    hidden.root.ept.memories(),
                    self.root.ept.memories(),
                    before.root.ept.view(),
                    hidden.root.ept.view(),
                    self.root.ept.view(),
                );
                super::proofs::lemma_quarantine_kept(before, *self);
                super::coverage::lemma_covers_root_same(before, *self);
                super::pool_side::lemma_hidden_same(before, *self);
                super::o1::table::lemma_extends::<E::F>(
                    before.root.ept.history(),
                    hidden.root.ept.history(),
                    self.root.ept.history(),
                    (self.root.ept.root_table() * 4096) as u64,
                    self.root.ept.max_leaf(),
                    self.root.ept.max_phys(),
                );
                super::o1::table::lemma_discs_root(before, *self);
                super::o1::release::lemma_unreached_kept(before, *self);
                proofs::lemma_unchanged(before, *self, pre@);
                super::o1::call::lemma_domain_same(before.root.iommu, self.root.iommu);
                hv_paging::table::proofs::lemma_growing_concat(
                    hidden.root.ept.history(),
                    before.root.ept.history().len() - 1,
                    self.root.ept.history(),
                );
                super::o1::call::lemma_kept_root(before, *self);
            }
            return (Err(Error::InsufficientMemory), pre);
        }
        let ghost domain_hid = self.root.iommu;
        if self.frames.deposit(frame).is_err() {
            self.root.reveal_to_devices(frame);
            self.root.ept.reveal(frame);
            proof {
                assert(I::REVEAL_DRAINS ==> self.drain_pending());
                super::o1::drops::lemma_drops_root_twice(before, hidden, *self);
                assert(self.root.ept.view() =~= before.root.ept.view());
                assert(self.root.iommu.view() =~= before.root.iommu.view());
                lemma_old_or_new_chain(
                    before.root.ept.memories(),
                    hidden.root.ept.memories(),
                    self.root.ept.memories(),
                    before.root.ept.view(),
                    hidden.root.ept.view(),
                    self.root.ept.view(),
                );
                super::proofs::lemma_quarantine_kept(before, *self);
                super::coverage::lemma_covers_root_same(before, *self);
                super::pool_side::lemma_hidden_same(before, *self);
                super::o1::table::lemma_extends::<E::F>(
                    before.root.ept.history(),
                    hidden.root.ept.history(),
                    self.root.ept.history(),
                    (self.root.ept.root_table() * 4096) as u64,
                    self.root.ept.max_leaf(),
                    self.root.ept.max_phys(),
                );
                super::o1::table::lemma_discs_root(before, *self);
                super::o1::release::lemma_unreached_kept(before, *self);
                proofs::lemma_unchanged(before, *self, pre@);
                super::o1::call::lemma_domain_hide(before.root.iommu, domain_hid, frame as nat);
                super::o1::call::lemma_domain_reveal(domain_hid, self.root.iommu, frame as nat);
                super::o1::call::lemma_domain_kept_trans(
                    before.root.iommu,
                    domain_hid,
                    self.root.iommu,
                );
                hv_paging::table::proofs::lemma_growing_concat(
                    hidden.root.ept.history(),
                    before.root.ept.history().len() - 1,
                    self.root.ept.history(),
                );
                super::o1::call::lemma_kept_root(before, *self);
            }
            return (Err(Error::InsufficientMemory), pre);
        }
        self.root.drain = true;
        let ghost mid = *self;
        self.pend(0);
        // The root's new generation starts at its EPT's current memory, which no longer
        // translates the frame.
        self.history = Ghost(
            self.history@.insert((ROOT, self.generation(ROOT)), self.root.ept.view()),
        );
        self.from = Ghost(
            started(
                self.from@,
                ROOT,
                before.generation(ROOT) + 1,
                self.generation(ROOT),
                (self.root.ept.memories().len() - 1) as nat,
            ),
        );
        proof {
            super::proofs::lemma_pended(mid.quarantine@, mid.pending, 0, *self);
            super::coverage::lemma_covers_root_bump(before, *self);
            super::pool_side::lemma_hidden_deposited(before, *self, frame as nat);
            super::o1::table::lemma_discs_root(before, *self);
            super::o1::release::lemma_unreached_kept(before, *self);
            super::o1::drops::lemma_drops_root(before, mid);
            super::o1::drops::lemma_drops_pended(mid, *self, 0);
            proofs::lemma_deposited(before, mid, *self, pre@, frame as nat);
            super::o1::call::lemma_domain_hide(before.root.iommu, mid.root.iommu, frame as nat);
            super::o1::call::lemma_kept_root(before, mid);
            super::o1::call::lemma_kept_root(mid, *self);
            super::o1::call::lemma_kept_trans(*self, mid, before);
        }
        (Ok(()), Ghost(deposit(pre@, frame as nat)))
    }

    /// One rep of WithdrawMemory: a free pool frame, which hv picks, is the root's again, and its
    /// EPT and identity domain translate it. The rep fails only if the pool has no free frame.
    pub fn withdraw_memory(&mut self, pre: Ghost<State>) -> (r: (Result<u64, Error>, Ghost<State>))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
            super::o1::call::kept(*final(self), *old(self)),
            old(self).drain_pending() ==> final(self).drain_pending(),
            r.0 is Ok && I::REVEAL_DRAINS ==> final(self).drain_pending(),
            match r.0 {
                Ok(frame) => {
                    &&& rep_ok(pre@, Rep::Withdraw, Output::Frame { frame: frame as nat })
                    &&& r.1@ == rep_effect(
                        pre@,
                        Rep::Withdraw,
                        Output::Frame { frame: frame as nat },
                    )
                },
                Err(e) => {
                    &&& e == Error::Invalid(Reason::NoResources)
                    &&& !rep_valid(pre@, Rep::Withdraw)
                    &&& r.1@ == pre@
                },
            },
    {
        // A withdrawal takes a free pool frame, so the pending invalidation, if any, is done first:
        // no table that a CPU may still walk goes back to the root.
        let ghost start = *self;
        self.finish_pending();
        let ghost before = *self;
        proof {
            assert(before.refines_reps(pre@));
            super::proofs::lemma_none_quarantined(before);
        }
        let withdrawn = self.frames.withdraw();
        proof {
            hv_mm::frames::refinement::lemma_withdraw(pre@, self.frames@, withdrawn);
        }
        let frame = match withdrawn {
            Ok(frame) => frame,
            Err(_) => {
                proof {
                    super::proofs::lemma_caches_kept(before, *self);
                    proofs::lemma_unchanged(before, *self, pre@);
                    super::o1::call::lemma_kept_root(before, *self);
                    super::o1::call::lemma_kept_trans(*self, before, start);
                }
                return (Err(Error::Invalid(Reason::NoResources)), pre);
            },
        };
        proof {
            assert(before.frames@[frame as nat] is HvPool);
            assert(!pre@.frames[frame as nat].root_accessible());
            assert(!before.root.ept.view().contains_key(frame as nat));
        }
        self.root.ept.reveal(frame);
        self.root.reveal_to_devices(frame);
        // Revealing the frame grows the root's address space within its generation.
        self.history = Ghost(
            self.history@.insert((ROOT, self.generation(ROOT)), self.root.ept.view()),
        );
        proof {
            super::proofs::lemma_quarantine_kept(before, *self);
            super::coverage::lemma_covers_root_grow(before, *self);
            super::pool_side::lemma_hidden_withdrawn(before, *self, frame as nat);
            super::o1::table::lemma_discs_root(before, *self);
            super::o1::release::lemma_unreached_kept(before, *self);
            super::o1::drops::lemma_drops_root(before, *self);
            proofs::lemma_withdrawn(before, *self, pre@, frame as nat);
            super::o1::call::lemma_domain_reveal(before.root.iommu, self.root.iommu, frame as nat);
            super::o1::call::lemma_kept_root(before, *self);
            super::o1::call::lemma_kept_trans(*self, before, start);
        }
        (Ok(frame), Ghost(withdraw(pre@, frame as nat)))
    }
}

} // verus!
