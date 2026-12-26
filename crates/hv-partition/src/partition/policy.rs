// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The children's policies (§4.8): the MSRs that hv handles for a child, while its VPs' accesses to
//! the others exit to the VMM. A child's VMM sets them while the child is in setup, and the VP
//! directory holds them for the VPs' dispatches, which don't take the lock. A fast path's MSRs are
//! held whole or not at all, and only where hv has the fast path. The hypercall policy, the TLFS
//! hypercalls that hv handles for a child through the enlightenments' fast paths, holds the remote
//! TLB flush's four calls (fast path 1) or none, the only fast path with calls that hv can have:
//! the table keeps which, and the VP directory publishes it to the VPs' dispatches.

#[cfg(verus_only)]
use super::spec::code_set;
use super::*;
#[cfg(verus_only)]
use crate::ports::spec::msr_set;
use hv_abi_verus::policy::{
    MSR_GUEST_OS_ID, MSR_HYPERCALL, MSR_REFERENCE_TSC, MSR_TIME_REF_COUNT, MSR_TSC_FREQUENCY,
    MSR_VP_INDEX, MTRR_MSRS, REMOTE_FLUSH_HYPERCALLS,
};
#[cfg(verus_only)]
use hv_spec::hypercall::fast_path::{calls, fast_msrs, hypercall_policy_valid, msr_policy_valid};
#[cfg(verus_only)]
use hv_spec::hypercall::partition::{handleable_msrs, set_hypercall_policy, set_msr_policy};

#[cfg(verus_keep_ghost)]
pub(super) mod proofs;
#[cfg(test)]
mod tests;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// SetMsrPolicy: child `p`, which is in setup, handles the MSRs of `ranges`, each from its first
    /// MSR to its last, which hv must be able to handle; its VPs' accesses to every other MSR exit
    /// to the VMM. The ranges hold a fast path's MSRs whole or not at all, and only where hv has the
    /// fast path. A new child handles hv-abi's default MSRs, every MSR that hv can handle but the
    /// fast paths' MSRs, and its VMM leaves out those that it wants to intercept. The decoding
    /// refuses a range whose last MSR is below its first.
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
        // `any && paths & 0x20 == 0` can't hold while every platform has fast path 5
        // (`fast_paths_at`): the check keeps the ABI's rule should a platform ever lack it.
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
    /// `codes` for its VPs, the calls of fast paths that hv has, each fast path's whole: the remote
    /// TLB flush's four calls where hv has fast path 1, or none, in any order and each code once or
    /// more. A new child starts with none. Finalization needs the hypercall page's MSRs in the
    /// MSR policy of a child that has the flush's calls (fast path 1 needs fast path 0).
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
        let paths = fast_paths(self.tsc_hz);
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
            proofs::lemma_has_bits(pre@, paths);
            proofs::lemma_hypercall_policy_valid(pre@, p as nat, codes@, self.tsc_hz as nat);
        }
        let flush = match flush_policy(codes, paths) {
            Some(flush) => flush,
            None => return (Err(Error::Invalid(Reason::Parameter)), pre),
        };
        let ghost before = *self;
        let child = self.children[i].take().unwrap();
        self.children[i] = Some(Child { flush, ..child });
        self.vps.set_hypercall_policy(
            i as u16,
            if flush {
                2
            } else {
                0
            },
        );
        proof {
            assert(self.children@ =~= before.children@.update(i as int, self.children@[i as int]));
            stats::proofs::lemma_counted_slot(before, p as nat);
            stats::proofs::lemma_counted_same(before.child(p as nat), self.child(p as nat));
            stats::proofs::lemma_counted_update(
                before.children@,
                i as int,
                self.children@[i as int],
            );
            super::proofs::lemma_caches_kept(before, *self);
            proofs::lemma_hypercall_policy(before, *self, pre@, p as nat, code_set(codes@));
            crate::partition::o1::call::lemma_kept_root(before, *self);
        }
        (Ok(()), Ghost(set_hypercall_policy(pre@, p as nat, code_set(codes@))))
    }
}

/// The policy of hypercall codes `codes`, where hv has the fast paths of `paths` by bit: whether
/// they're the remote TLB flush's calls, each once or more and in any order, where hv has fast
/// path 1, or none; or no policy, for any other codes.
fn flush_policy(codes: &[u16], paths: u64) -> (r: Option<bool>)
    ensures
        r == if codes@.len() == 0 {
            Some(false)
        } else if code_set(codes@) == calls(1) && paths & 2 != 0 {
            Some(true)
        } else {
            None::<bool>
        },
{
    if codes.is_empty() {
        return Some(false);
    }
    let list = REMOTE_FLUSH_HYPERCALLS;
    // Which of the flush's calls the codes hold so far.
    let mut seen = [false;4];
    let mut k: usize = 0;
    proof {
        hv_spec::hypercall::fast_path::proofs::lemma_flush_calls();
        assert(codes@.take(0) =~= Seq::<u16>::empty());
    }
    while k < codes.len()
        invariant
            k <= codes@.len(),
            list == REMOTE_FLUSH_HYPERCALLS,
            forall|c: nat| #[trigger]
                calls(1).contains(c) <==> exists|j: int| 0 <= j < 4 && c == list@[j] as nat,
            code_set(codes@.take(k as int)).subset_of(calls(1)),
            forall|j: int|
                0 <= j < 4 ==> #[trigger] seen@[j] == code_set(codes@.take(k as int)).contains(
                    list@[j] as nat,
                ),
        decreases codes@.len() - k,
    {
        let code = codes[k];
        proof {
            assert(codes@.take(k + 1).drop_last() =~= codes@.take(k as int));
            assert(codes@.take(k + 1).last() == code);
        }
        let mut j: usize = 0;
        while j < 4 && list[j] != code
            invariant
                j <= 4,
                forall|m: int| 0 <= m < j ==> list@[m] != code,
            decreases 4 - j,
        {
            j += 1;
        }
        if j == 4 {
            proof {
                proofs::lemma_code_set_holds(codes@, k as int);
            }
            return None;
        }
        seen[j] = true;
        k += 1;
    }
    proof {
        assert(codes@.take(codes@.len() as int) =~= codes@);
    }
    if seen[0] && seen[1] && seen[2] && seen[3] && paths & 2 != 0 {
        proof {
            assert(code_set(codes@) =~= calls(1));
        }
        Some(true)
    } else {
        None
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
        r.0 == !fast_msrs(5).disjoint(msr_set(ranges@)),
        r.1 == fast_msrs(5).subset_of(msr_set(ranges@)),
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
