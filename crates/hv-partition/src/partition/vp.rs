// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP calls (§4.4, §4.8), which run under the lock that serializes the partition, memory, and
//! VP calls. Each VP's record holds its state in pool frames, and the VP directory, which
//! DispatchVp reads without the lock, holds the VP's run-owner word.

use hv_mm::table::Owner;

use super::*;
use crate::ports::vps::MAX_VPS;
#[cfg(verus_only)]
use hv_spec::hypercall::vp as model;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::max_vps;
#[cfg(verus_only)]
use hv_spec::prim::VpRef;
#[cfg(verus_only)]
use spec::in_use;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// CreateVp: VP `index` of child `p`, which is in setup and has no such VP, with the run page
    /// of root frames `run_page`, which are the root's RAM, not shared, and no VP's run page. The
    /// VP's records come from the pool, so the call may fail with InsufficientMemory, and the
    /// root then deposits more and calls again. The VP keeps `p`'s EPT root, which the table reads
    /// here, under the lock, for the VP's dispatches, which don't take it. hv-abi fixes the most
    /// VPs a child can have, which hv-spec's ABI module relates to `MAX_VPS`, and the decoding
    /// refuses a run page whose two frames are one.
    pub fn create_vp(&mut self, p: u64, index: u32, run_page: [u64; 2], pre: Ghost<State>) -> (r: (
        Result<(), Error>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
            max_vps() == MAX_VPS as nat,
            run_page[0] != run_page[1],
        ensures
            final(self).refines(r.1@),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let pages = set![run_page[0] as nat, run_page[1] as nat];
                let call = Call::CreateVp { vp: v, run_page: pages };
                match r.0 {
                    Ok(()) => {
                        &&& valid(pre@, call)
                        &&& pool_moves(model::create(pre@, v, pages), r.1@)
                    },
                    Err(Error::InsufficientMemory) => valid(pre@, call) && r.1@ == pre@,
                    Err(Error::Invalid(reason)) => {
                        &&& !valid(pre@, call)
                        &&& r.1@ == pre@
                        &&& match reason {
                            Reason::Partition => !pre@.is_child(p as nat),
                            Reason::State => pre@.is_child(p as nat)
                                && pre@.partitions[p as nat].phase is Finalized,
                            Reason::VpIndex => index >= MAX_VPS,
                            Reason::InUse => pre@.has_vp(v) || exists|f: Frame| #[trigger]
                                pages.contains(f) && in_use(pre@, f),
                            Reason::Access => exists|f: Frame| #[trigger]
                                pages.contains(f) && !root_ram(pre@, f),
                            _ => false,
                        }
                    },
                }
            }),
    {
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let ghost pages = set![run_page[0] as nat, run_page[1] as nat];
        let i = match self.slot(p) {
            Some(i) => i,
            None => return (Err(Error::Invalid(Reason::Partition)), pre),
        };
        match self.child_at(i).phase {
            Phase::Setup => {},
            Phase::Finalized => return (Err(Error::Invalid(Reason::State)), pre),
        }
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        if index >= MAX_VPS {
            return (Err(Error::Invalid(Reason::VpIndex)), pre);
        }
        if self.vps.exists(i as u16, index) {
            return (Err(Error::Invalid(Reason::InUse)), pre);
        }
        proof {
            super::proofs::lemma_run_pages(*self, pre@);
        }
        if let Err(reason) = self.run_page_frame(run_page[0]) {
            proof {
                assert(pages.contains(run_page[0] as nat));
            }
            return (Err(Error::Invalid(reason)), pre);
        }
        if let Err(reason) = self.run_page_frame(run_page[1]) {
            proof {
                assert(pages.contains(run_page[1] as nat));
            }
            return (Err(Error::Invalid(reason)), pre);
        }
        proof {
            assert(model::run_page_valid(pre@, pages));
        }
        let ept = self.child_at(i).space.root();
        let ghost before = *self;
        match self.vps.create(&mut self.frames, i as u16, index, ept, run_page) {
            Ok(()) => {
                proof {
                    proofs::lemma_created(before, *self, pre@, v, pages);
                }
                (Ok(()), Ghost(State { frames: self.frames@, ..model::create(pre@, v, pages) }))
            },
            Err(_) => {
                proof {
                    proofs::lemma_kept(before, *self, pre@);
                }
                (Err(Error::InsufficientMemory), pre)
            },
        }
    }

    /// DeleteVp: VP `index` of child `p`, which is idle, goes away, and its records return to the
    /// pool; its run page is the root's alone again. A VP that a dispatch runs can't be deleted:
    /// the call then fails, and the lock holder's view, where every VP is idle, stays as it was,
    /// while the state in which the call takes effect has the VP running.
    pub fn delete_vp(&mut self, p: u64, index: u32, pre: Ghost<State>) -> (r: (
        Result<(), Error>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let call = Call::DeleteVp { vp: v };
                match r.0 {
                    Ok(()) => {
                        &&& valid(pre@, call)
                        &&& pool_moves(model::delete(pre@, v), r.1@)
                    },
                    Err(e) => {
                        &&& r.1@ == pre@
                        &&& match e {
                            Error::Invalid(Reason::Partition) => !pre@.is_child(p as nat),
                            Error::Invalid(Reason::VpIndex) => pre@.is_child(p as nat)
                                && !pre@.has_vp(v),
                            Error::Invalid(Reason::VpState) => pre@.is_child(p as nat)
                                && pre@.has_vp(v) && pre@.partitions[p as nat].phase is Finalized,
                            _ => false,
                        }
                    },
                }
            }),
    {
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let i = match self.slot(p) {
            Some(i) => i,
            None => return (Err(Error::Invalid(Reason::Partition)), pre),
        };
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        if !self.vps.exists(i as u16, index) {
            return (Err(Error::Invalid(Reason::VpIndex)), pre);
        }
        let ghost before = *self;
        match self.vps.delete(&mut self.frames, i as u16, index) {
            Ok(()) => {
                proof {
                    proofs::lemma_deleted(before, *self, pre@, v);
                }
                (Ok(()), Ghost(State { frames: self.frames@, ..model::delete(pre@, v) }))
            },
            Err(_) => {
                proof {
                    proofs::lemma_kept(before, *self, pre@);
                }
                (Err(Error::Invalid(Reason::VpState)), pre)
            },
        }
    }

    /// Whether root frame `frame` can be in a new VP's run page: the root's RAM, not shared, and no
    /// VP's run page.
    fn run_page_frame(&self, frame: u64) -> (r: Result<(), Reason>)
        requires
            self.wf(),
        ensures
            ({
                let f = frame as nat;
                let frames = self.frames@;
                let run_page = exists|p: nat, i: nat|
                    #![trigger self.vps.vps(p)[i].run_page.contains(f)]
                    self.vps.vps(p).contains_key(i) && self.vps.vps(p)[i].run_page.contains(f);
                match r {
                    Ok(()) => frames.contains_key(f) && frames[f] is Root && !run_page,
                    Err(Reason::InUse) => (frames.contains_key(f) && frames[f] is Shared)
                        || run_page,
                    Err(Reason::Access) => !(frames.contains_key(f) && (frames[f] is Root
                        || frames[f] is Shared)),
                    Err(_) => false,
                }
            }),
    {
        let table = self.frames.table();
        if frame >= table.frames() {
            return Err(Reason::Access);
        }
        match table.owner(frame) {
            Owner::Root => {},
            Owner::Shared { .. } => return Err(Reason::InUse),
            _ => return Err(Reason::Access),
        }
        if self.vps.in_run_page(frame) {
            return Err(Reason::InUse);
        }
        Ok(())
    }
}

} // verus!
