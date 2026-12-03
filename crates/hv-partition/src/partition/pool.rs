// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The pool calls (§4.5, §4.8), one rep at a time: the root deposits frames into hv's pool for
//! its children's metadata, and withdraws the free ones.
//!
//! A pool frame is out of the root's reach, and its devices': the root's EPT and its identity
//! device domain hide it. Withdrawing a frame reveals it again, which needs no memory, and adds
//! translations, which needs no invalidation.

use super::*;
#[cfg(verus_only)]
use hv_spec::hypercall::memory::withdraw;
#[cfg(verus_only)]
use hv_spec::hypercall::rep::{rep_effect, rep_ok, rep_valid};
#[cfg(verus_only)]
use hv_spec::hypercall::{Output, Rep};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(test)]
mod tests;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu> Partitions<A, S, E, I> {
    /// One rep of WithdrawMemory: a free pool frame, which hv picks, is the root's again, and its
    /// EPT and identity domain translate it. The rep fails only if the pool has no free frame.
    pub fn withdraw_memory(&mut self, pre: Ghost<State>) -> (r: (Result<u64, Error>, Ghost<State>))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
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
        let ghost before = *self;
        let withdrawn = self.frames.withdraw();
        proof {
            hv_mm::frames::refinement::lemma_withdraw(pre@, self.frames@, withdrawn);
        }
        let frame = match withdrawn {
            Ok(frame) => frame,
            Err(_) => {
                proof {
                    proofs::lemma_unchanged(before, *self, pre@);
                }
                return (Err(Error::Invalid(Reason::NoResources)), pre);
            },
        };
        proof {
            assert(before.frames@[frame as nat] is HvPool);
        }
        self.root.ept.reveal(frame);
        self.root.iommu.reveal(frame);
        proof {
            proofs::lemma_withdrawn(before, *self, pre@, frame as nat);
        }
        (Ok(frame), Ghost(withdraw(pre@, frame as nat)))
    }
}

} // verus!
