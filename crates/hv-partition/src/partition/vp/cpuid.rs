// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's VPs' CPUID tables (§4.8): what hv can virtualize for each CPUID leaf, from which the
//! VMM builds its VPs' tables, and the tables, which a VP's CPUID exits read. A VP's table is
//! its own, keyed by leaf and, where the entry says that it's significant, subleaf, and its VMM
//! fills it while the child is in setup.

use super::*;
#[cfg(verus_only)]
use crate::ports::spec::cpuid_of;
use crate::ports::vps::CpuidEntry;
use hv_abi_verus::policy::LEAF_1_APIC;
#[cfg(verus_only)]
use hv_spec::abi;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::proofs::cpuid::lemma_cpuid_allowed_in;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::{cpuid_allowed, cpuid_allowed_in, pkru_saved, set_cpuid};
#[cfg(verus_only)]
use hv_spec::state::CpuidKey;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(test)]
mod tests;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// GetSupportedCpuid: what hv can virtualize for each CPUID leaf and subleaf of `queries`,
    /// into `results`, in order: EAX, EBX, ECX, and EDX. The VMM builds its VPs' CPUID tables from
    /// them.
    pub fn get_supported_cpuid(&self, queries: &[(u32, u32)], results: &mut [[u32; 4]])
        requires
            queries@.len() <= old(results)@.len(),
        ensures
            final(results)@.len() == old(results)@.len(),
            forall|k: int|
                #![trigger final(results)@[k]]
                0 <= k < queries@.len() ==> V::supported(
                    (queries@[k].0 as nat, queries@[k].1 as nat),
                ) == (
                    final(results)@[k][0] as nat,
                    final(results)@[k][1] as nat,
                    final(results)@[k][2] as nat,
                    final(results)@[k][3] as nat,
                ),
    {
        let mut k: usize = 0;
        while k < queries.len()
            invariant
                k <= queries@.len() <= results@.len(),
                results@.len() == old(results)@.len(),
                forall|j: int|
                    #![trigger results@[j]]
                    0 <= j < k ==> V::supported((queries@[j].0 as nat, queries@[j].1 as nat)) == (
                        results@[j][0] as nat,
                        results@[j][1] as nat,
                        results@[j][2] as nat,
                        results@[j][3] as nat,
                    ),
            decreases queries@.len() - k,
        {
            let (leaf, subleaf) = queries[k];
            results[k] = self.vps.supported_cpuid(leaf, subleaf);
            k += 1;
        }
    }

    /// SetVpCpuid: merges `entries`, whose keys are distinct, into the CPUID table of VP `index` of
    /// child `p`, which is in setup; an entry replaces the table's for its key. hv must accept each
    /// entry: any results in the hypervisor leaves, which the VMM emulates, and elsewhere only
    /// features that hv can virtualize, those of its own local APIC only in a stage B child. The
    /// merged table must also keep the VP's PKRU: it may report protection keys only with XSAVE's
    /// PKRU component (`pkru_saved`), and otherwise the call fails as an XSAVE entry would. The
    /// table is in pool frames, so the call may fail with InsufficientMemory, and the root then
    /// deposits more and calls again.
    pub fn set_vp_cpuid(
        &mut self,
        p: u64,
        index: u32,
        entries: &[CpuidEntry],
        pre: Ghost<State>,
    ) -> (r: (Result<(), Error>, Ghost<State>))
        requires
            old(self).refines(pre@),
            inv(pre@),
            forall|key: CpuidKey, result: (nat, nat, nat, nat)| #[trigger]
                cpuid_allowed(key, result) == V::cpuid_allowed(key, result),
            forall|a: int, b: int|
                #![trigger entries@[a], entries@[b]]
                0 <= a < b < entries@.len() ==> entries@[a]@.0 != entries@[b]@.0,
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let apic = pre@.partitions[p as nat].apic;
                let table = cpuid_of(entries@);
                let call = Call::SetVpCpuid { vp: v, entries: table };
                match r.0 {
                    Ok(()) => {
                        &&& valid(pre@, call)
                        &&& pool_moves(set_cpuid(pre@, v, table), r.1@)
                    },
                    Err(Error::InsufficientMemory) => valid(pre@, call) && r.1@ == pre@,
                    Err(Error::Invalid(reason)) => {
                        &&& !valid(pre@, call)
                        &&& r.1@ == pre@
                        &&& match reason {
                            Reason::Partition => !pre@.is_child(p as nat),
                            Reason::State => pre@.is_child(p as nat)
                                && pre@.partitions[p as nat].phase is Finalized,
                            Reason::VpIndex => in_setup(pre@, p as nat) && !pre@.has_vp(v),
                            Reason::Cpuid => exists|key: CpuidKey| #[trigger]
                                table.contains_key(key) && !cpuid_allowed_in(apic, key, table[key])
                                    && key.leaf != 0xd,
                            Reason::CpuidXsave => (exists|key: CpuidKey| #[trigger]
                                table.contains_key(key) && !cpuid_allowed_in(apic, key, table[key])
                                    && key.leaf == 0xd) || (pre@.has_vp(v) && !pkru_saved(
                                pre@.vp(v).cpuid.union_prefer_right(table),
                            )),
                            _ => false,
                        }
                        &&& reason is Cpuid || reason is CpuidXsave ==> {
                            &&& in_setup(pre@, p as nat)
                            &&& pre@.has_vp(v)
                            &&& reason == spec::cpuid_reason(apic, entries@, 0)
                        }
                    },
                }
            }),
    {
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let ghost table = cpuid_of(entries@);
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
        let apic = self.child_at(i).apic;
        if !self.vps.exists(i as u16, index) {
            return (Err(Error::Invalid(Reason::VpIndex)), pre);
        }
        proof {
            assert(in_setup(pre@, p as nat) && pre@.has_vp(v));
            assert(apic == pre@.partitions[p as nat].apic);
        }
        let mut k: usize = 0;
        while k < entries.len()
            invariant
                k <= entries@.len(),
                self.refines(pre@),
                v == (VpRef { partition: p as nat, index: index as nat }),
                table == cpuid_of(entries@),
                in_setup(pre@, p as nat),
                pre@.has_vp(v),
                apic == pre@.partitions[p as nat].apic,
                forall|key: CpuidKey, result: (nat, nat, nat, nat)| #[trigger]
                    cpuid_allowed(key, result) == V::cpuid_allowed(key, result),
                forall|a: int, b: int|
                    #![trigger entries@[a], entries@[b]]
                    0 <= a < b < entries@.len() ==> entries@[a]@.0 != entries@[b]@.0,
                forall|j: int|
                    #![trigger entries@[j]]
                    0 <= j < k ==> cpuid_allowed_in(apic, entries@[j]@.0, entries@[j]@.1),
            decreases entries@.len() - k,
        {
            let entry = entries[k];
            proof {
                lemma_cpuid_allowed_in(apic, entry@.0, entry@.1);
            }
            if !self.vps.allowed(entry) || !apic && has_apic_features(entry) {
                proof {
                    proofs::lemma_cpuid_of_entry(entries@, k as int);
                    let key = entries@[k as int]@.0;
                    assert(entry == entries@[k as int]);
                    proofs::lemma_cpuid_refused(pre@, v, table, key);
                    proofs::lemma_cpuid_reason(apic, entries@, k as nat);
                }
                if entry.leaf == 0xd {
                    return (Err(Error::Invalid(Reason::CpuidXsave)), pre);
                }
                return (Err(Error::Invalid(Reason::Cpuid)), pre);
            }
            k += 1;
        }
        proof {
            proofs::lemma_cpuid_accepted(apic, entries@);
            assert(pre@.vp(v) == self.vps.vps(i as nat)[index as nat]);
        }
        if !self.vps.keeps_pkru(i as u16, index, entries) {
            proof {
                proofs::lemma_cpuid_reason(apic, entries@, entries@.len());
            }
            return (Err(Error::Invalid(Reason::CpuidXsave)), pre);
        }
        let ghost before = *self;
        match self.vps.set_cpuid(&mut self.frames, i as u16, index, entries) {
            Ok(()) => {
                proof {
                    proofs::lemma_cpuid(before, *self, pre@, v, table);
                }
                (Ok(()), Ghost(State { frames: self.frames@, ..set_cpuid(pre@, v, table) }))
            },
            Err(_) => {
                proof {
                    super::proofs::lemma_kept(before, *self, pre@);
                }
                (Err(Error::InsufficientMemory), pre)
            },
        }
    }
}

/// Whether CPUID entry `entry` sets a feature of hv's own local APIC (hv-spec's
/// `abi::has_apic_features`): hv-abi's `LEAF_1_APIC`, TSC-deadline mode, for leaf 1, which only a
/// stage B child's VPs have.
fn has_apic_features(entry: CpuidEntry) -> (r: bool)
    ensures
        r == abi::has_apic_features(entry@.0, entry@.1),
{
    proof {
        reveal(abi::has_apic_features);
    }
    let apic = if entry.leaf == 1 {
        LEAF_1_APIC
    } else {
        [0, 0, 0, 0]
    };
    let r = entry.result;
    r[0] & apic[0] != 0 || r[1] & apic[1] != 0 || r[2] & apic[2] != 0 || r[3] & apic[3] != 0
}

} // verus!
