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
use crate::ports::Rights;
#[cfg(verus_only)]
use hv_spec::hypercall::memory::{protect, unmap};
#[cfg(verus_only)]
use hv_spec::hypercall::rep::{rep_effect, rep_ok, rep_output, rep_valid};
#[cfg(verus_only)]
use hv_spec::hypercall::{Output, Rep};
#[cfg(verus_only)]
use hv_spec::prim::Mapping;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

impl<A: AddressSpace, S: Shootdown> Partitions<A, S> {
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
    /// translations they removed or narrowed flushes it, and acks, before the call returns.
    pub fn end_reps(&mut self)
        requires
            old(self).wf(),
        ensures
            forall|s: State|
                #![trigger final(self).refines(s)]
                old(self).refines_reps(s) ==> final(self).refines(s),
    {
        let ghost before = *self;
        if let Some((p, generation)) = self.pending {
            self.cpus.invalidate(p, generation);
            self.pending = None;
        }
        proof {
            assert forall|s: State|
                #![trigger self.refines(s)]
                before.refines_reps(s) implies self.refines(s) by {
                proofs::lemma_ended(before, *self, s);
            }
        }
    }

    /// Leaves an invalidation of partition `p` at `generation` pending, after carrying out the one
    /// that another partition left, if any.
    fn pend(&mut self, p: u16, generation: u64)
        ensures
            final(self).frames == old(self).frames,
            final(self).children == old(self).children,
            final(self).generation == old(self).generation,
            final(self).pending == Some((p, generation)),
            final(self).cpus_now() == spec::others_flushed(
                old(self).cpus_now(),
                old(self).pending,
                p,
            ),
    {
        match self.pending {
            Some((q, g)) if q != p => self.cpus.invalidate(q, g),
            _ => {},
        }
        self.pending = Some((p, generation));
    }

    /// One rep of UnmapGpaPages: guest frame `gfn` of child `p`, if it's mapped, is unmapped, and
    /// its frame is the root's alone again; the tables that empty return to the pool. A guest
    /// frame that isn't mapped is skipped. The rep fails only if `p` isn't a child.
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
                    Err(e) => e == Error::Invalid(Reason::Partition) && !rep_valid(pre@, rep)
                        && r.1@ == pre@,
                }
            }),
    {
        let i = match self.slot(p) {
            Some(i) => i,
            None => return (Err(Error::Invalid(Reason::Partition)), pre),
        };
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
        self.generation = next(self.generation);
        self.children[i] = Some(Child { generation: self.generation, ..child });
        let ghost mid = *self;
        proof {
            assert(mid.children@ =~= before.children@.update(i as int, mid.children@[i as int]));
        }
        // The frame was shared with the child alone, so it's the root's alone again.
        let _unshared = self.frames.unshare(frame, i as u16);
        self.pend(i as u16, self.generation);
        proof {
            proofs::lemma_unmapped(before, mid, *self, pre@, p as nat, gfn as nat, _unshared);
        }
        (Ok(()), Ghost(State { frames: self.frames@, ..unmap(pre@, p as nat, gfn as nat) }))
    }

    /// One rep of ProtectGpaPages: guest frame `gfn` of child `p`, which is mapped, gets rights
    /// `rights`, which are readable.
    pub fn protect_gpa(&mut self, p: u64, gfn: u64, rights: Rights, pre: Ghost<State>) -> (r: (
        Result<(), Error>,
        Ghost<State>,
    ))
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
                    large: false,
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
        if !rights.read || self.child_at(i).space.lookup(gfn).is_none() {
            return (Err(Error::Invalid(Reason::Parameter)), pre);
        }
        let ghost before = *self;
        let mut child = self.children[i].take().unwrap();
        child.space.protect(gfn, rights);
        self.generation = next(self.generation);
        self.children[i] = Some(Child { generation: self.generation, ..child });
        let ghost mid = *self;
        proof {
            assert(mid.children@ =~= before.children@.update(i as int, mid.children@[i as int]));
        }
        self.pend(i as u16, self.generation);
        proof {
            proofs::lemma_protected(before, mid, *self, pre@, p as nat, gfn as nat, rights@);
        }
        (Ok(()), Ghost(protect(pre@, p as nat, gfn as nat, rights@)))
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
}

} // verus!
