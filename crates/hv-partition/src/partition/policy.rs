// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The children's policies (§4.8): the MSRs that hv handles for a child, while its VPs' accesses to
//! the others exit to the VMM. A child's VMM sets them while the child is in setup, and the VP
//! directory holds them for the VPs' dispatches, which don't take the lock. A fast path's MSRs are
//! held whole or not at all, and only where hv has the fast path. The hypercall policy, the TLFS
//! hypercalls that hv handles for a child through the enlightenments' fast paths, stays empty:
//! none of the fast paths that hv has takes a hypercall yet.

#[cfg(verus_only)]
use super::spec::code_set;
use super::*;
#[cfg(verus_only)]
use crate::ports::spec::msr_set;
use hv_abi_verus::policy::{
    MSR_GUEST_OS_ID, MSR_HYPERCALL, MSR_REFERENCE_TSC, MSR_TIME_REF_COUNT, MSR_TSC_FREQUENCY,
    MSR_VP_INDEX, MTRR_MSRS,
};
#[cfg(verus_only)]
use hv_spec::hypercall::fast_path::{hypercall_policy_valid, msr_policy_valid, msrs};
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
    /// to the VMM. The ranges hold a fast path's MSRs whole or not at all, and only where hv has the
    /// fast path. A new child handles hv-abi's default MSRs, every MSR that hv can handle
    /// outside the hypervisor range, and its VMM leaves out those that it wants to intercept. The
    /// decoding refuses a range whose last MSR is below its first.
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
                            Error::Invalid(Reason::Parameter) => in_setup(pre@, p as nat) && !(
                            msrs.subset_of(handleable_msrs()) && msr_policy_valid(
                                pre@,
                                p as nat,
                                msrs,
                            )),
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
        // Each fast path's MSRs whole or not at all, and only where hv has the fast path, by its bit
        // (hv-spec's `fast_path::msr_policy_valid`): the hypercall page's (0), the VP index's (3),
        // reference time's (4), and the MTRRs' (5).
        let (id, page) = (holds(ranges, MSR_GUEST_OS_ID), holds(ranges, MSR_HYPERCALL));
        let (index, frequency) = (holds(ranges, MSR_VP_INDEX), holds(ranges, MSR_TSC_FREQUENCY));
        let (count, tsc) = (holds(ranges, MSR_TIME_REF_COUNT), holds(ranges, MSR_REFERENCE_TSC));
        let (any, all) = mtrrs_held(ranges);
        let paths = fast_paths(self.tsc_hz);
        proof {
            proofs::lemma_msr_policy_valid(pre@, p as nat, msr_set(ranges@));
            proofs::lemma_has_bits(pre@, paths);
        }
        if id != page || index != frequency || count != tsc || any && !all || id && paths & 1 == 0
            || index && paths & 8 == 0 || count && paths & 0x10 == 0 || any && paths & 0x20 == 0 {
            return (Err(Error::Invalid(Reason::Parameter)), pre);
        }
        let ghost before = *self;
        self.vps.set_msr_policy(i as u16, ranges);
        proof {
            proofs::lemma_msr_policy(before, *self, pre@, p as nat, msr_set(ranges@));
        }
        (Ok(()), Ghost(set_msr_policy(pre@, p as nat, msr_set(ranges@))))
    }

    /// SetHypercallPolicy: child `p`, which is in setup, has hv handle the TLFS hypercalls of
    /// `codes` for its VPs, the calls of fast paths that hv has, each fast path's whole. None of the
    /// fast paths that hv has takes a hypercall yet, so it refuses every code, and a child keeps the
    /// empty policy that it starts with.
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
                proofs::lemma_no_fast_paths(pre@, p as nat, codes@, self.tsc_hz as nat);
            }
            return (Err(Error::Invalid(Reason::Parameter)), pre);
        }
        proof {
            proofs::lemma_hypercall_policy_kept(pre@, p as nat);
        }
        (Ok(()), pre)
    }
}

/// Whether the MSRs of `ranges`, each from its first MSR to its last, hold `msr`.
fn holds(ranges: &[(u32, u32)], msr: u32) -> (b: bool)
    ensures
        b == msr_set(ranges@).contains(msr as nat),
{
    let mut found = false;
    let mut k: usize = 0;
    proof {
        assert(ranges@.take(0) =~= Seq::<(u32, u32)>::empty());
    }
    while k < ranges.len()
        invariant
            k <= ranges@.len(),
            found == msr_set(ranges@.take(k as int)).contains(msr as nat),
        decreases ranges@.len() - k,
    {
        proof {
            proofs::lemma_msr_set_take(ranges@, k as int);
        }
        let (first, last) = ranges[k];
        found = found || first <= msr && msr <= last;
        k += 1;
    }
    proof {
        assert(ranges@.take(ranges@.len() as int) =~= ranges@);
    }
    found
}

/// Whether the MSRs of `ranges` hold any of fast path 5's MSRs, IA32_MTRRCAP, the MTRRs, and
/// SYSCFG, and whether they hold all of them.
fn mtrrs_held(ranges: &[(u32, u32)]) -> (r: (bool, bool))
    ensures
        r.0 == !msrs(5).disjoint(msr_set(ranges@)),
        r.1 == msrs(5).subset_of(msr_set(ranges@)),
{
    let ghost set = msr_set(ranges@);
    let (mut any, mut all) = (false, true);
    let mut i: usize = 0;
    while i < MTRR_MSRS.len()
        invariant
            i <= MTRR_MSRS@.len(),
            set == msr_set(ranges@),
            any == exists|j: int| 0 <= j < i && #[trigger] set.contains(MTRR_MSRS@[j] as nat),
            all == forall|j: int| 0 <= j < i ==> #[trigger] set.contains(MTRR_MSRS@[j] as nat),
        decreases MTRR_MSRS@.len() - i,
    {
        let held = holds(ranges, MTRR_MSRS[i]);
        any = any || held;
        all = all && held;
        i += 1;
    }
    proof {
        proofs::lemma_mtrrs_held(set);
    }
    (any, all)
}

} // verus!
