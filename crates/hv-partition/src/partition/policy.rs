// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The children's policies (§4.8): the MSRs that hv handles for a child, while its VPs' accesses to
//! the others exit to the VMM. A child's VMM sets them while the child is in setup, and the VP
//! directory holds them for the VPs' dispatches, which don't take the lock. The hypercall policy,
//! the TLFS hypercalls that hv handles for a child through the enlightenments' fast paths, stays
//! empty: hv has none of the fast paths yet.

#[cfg(verus_only)]
use super::spec::code_set;
use super::*;
#[cfg(verus_only)]
use crate::ports::spec::msr_set;
#[cfg(verus_only)]
use hv_spec::hypercall::fast_path::hypercall_policy_valid;
#[cfg(verus_only)]
use hv_spec::hypercall::fast_path::proofs::lemma_msr_policy_plain;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::{handleable_msrs, set_hypercall_policy, set_msr_policy};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(test)]
mod tests;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// SetMsrPolicy: child `p`, which is in setup, handles the MSRs of `ranges`, each from its first
    /// MSR to its last, which hv must be able to handle; its VPs' accesses to every other MSR exit
    /// to the VMM. A new child handles hv-abi's default MSRs, every MSR that hv can handle, and its
    /// VMM leaves out those that it wants to intercept. The decoding refuses a range whose last MSR
    /// is below its first.
    pub fn set_msr_policy(&mut self, p: u64, ranges: &[(u32, u32)], pre: Ghost<State>) -> (r: (
        Result<(), Error>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
            V::handleable() == handleable_msrs(),
            forall|k: int| 0 <= k < ranges@.len() ==> #[trigger] ranges@[k].0 <= ranges@[k].1,
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            ({
                let msrs = msr_set(ranges@);
                let call = Call::SetMsrPolicy { partition: p as nat, msrs };
                match r.0 {
                    Ok(()) => {
                        &&& valid(pre@, call)
                        &&& r.1@ == set_msr_policy(pre@, p as nat, msrs)
                    },
                    Err(e) => {
                        &&& !valid(pre@, call)
                        &&& r.1@ == pre@
                        &&& match e {
                            Error::Invalid(Reason::Partition) => !pre@.is_child(p as nat),
                            Error::Invalid(Reason::State) => pre@.is_child(p as nat)
                                && pre@.partitions[p as nat].phase is Finalized,
                            Error::Invalid(Reason::Parameter) => in_setup(pre@, p as nat)
                                && !msrs.subset_of(handleable_msrs()),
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
        match self.child_at(i).phase {
            Phase::Setup => {},
            Phase::Finalized => return (Err(Error::Invalid(Reason::State)), pre),
        }
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
            assert(ranges@.take(0) =~= Seq::<(u32, u32)>::empty());
        }
        let mut k: usize = 0;
        while k < ranges.len()
            invariant
                k <= ranges@.len(),
                self.refines(pre@),
                in_setup(pre@, p as nat),
                V::handleable() == handleable_msrs(),
                forall|m: int| 0 <= m < ranges@.len() ==> #[trigger] ranges@[m].0 <= ranges@[m].1,
                msr_set(ranges@.take(k as int)) <= V::handleable(),
            decreases ranges@.len() - k,
        {
            let (first, last) = ranges[k];
            proof {
                proofs::lemma_msr_set_take(ranges@, k as int);
            }
            if !self.vps.handles(first, last) {
                proof {
                    let m = choose|m: nat| first <= m <= last && !V::handleable().contains(m);
                    proofs::lemma_msr_set_holds(ranges@, k as int, m);
                }
                return (Err(Error::Invalid(Reason::Parameter)), pre);
            }
            k += 1;
        }
        proof {
            assert(ranges@.take(ranges@.len() as int) =~= ranges@);
        }
        let ghost before = *self;
        self.vps.set_msr_policy(i as u16, ranges);
        proof {
            proofs::lemma_msr_policy(before, *self, pre@, p as nat, msr_set(ranges@));
            lemma_msr_policy_plain(pre@, p as nat, msr_set(ranges@));
        }
        (Ok(()), Ghost(set_msr_policy(pre@, p as nat, msr_set(ranges@))))
    }

    /// SetHypercallPolicy: child `p`, which is in setup, has hv handle the TLFS hypercalls of
    /// `codes` for its VPs, the calls of fast paths that hv has, each fast path's whole. hv has
    /// none yet, so it refuses every code, and a child keeps the empty policy that it starts with.
    pub fn set_hypercall_policy(&mut self, p: u64, codes: &[u16], pre: Ghost<State>) -> (r: (
        Result<(), Error>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            ({
                let set = code_set(codes@);
                let call = Call::SetHypercallPolicy { partition: p as nat, codes: set };
                match r.0 {
                    Ok(()) => {
                        &&& valid(pre@, call)
                        &&& r.1@ == set_hypercall_policy(pre@, p as nat, set)
                    },
                    Err(e) => {
                        &&& !valid(pre@, call)
                        &&& r.1@ == pre@
                        &&& match e {
                            Error::Invalid(Reason::Partition) => !pre@.is_child(p as nat),
                            Error::Invalid(Reason::State) => pre@.is_child(p as nat)
                                && pre@.partitions[p as nat].phase is Finalized,
                            Error::Invalid(Reason::Parameter) => in_setup(pre@, p as nat)
                                && !hypercall_policy_valid(pre@, p as nat, set),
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
        match self.child_at(i).phase {
            Phase::Setup => {},
            Phase::Finalized => return (Err(Error::Invalid(Reason::State)), pre),
        }
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        if !codes.is_empty() {
            proof {
                proofs::lemma_no_fast_paths(pre@, p as nat, codes@);
            }
            return (Err(Error::Invalid(Reason::Parameter)), pre);
        }
        proof {
            proofs::lemma_hypercall_policy_kept(pre@, p as nat);
        }
        (Ok(()), pre)
    }
}

} // verus!
