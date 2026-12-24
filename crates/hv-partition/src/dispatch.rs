// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.
//! The partition and memory calls as hv's dispatcher hands them over (hv-hypercall's
//! `PartitionCalls` and `MemoryCalls`), and the table's counters for its Stats call: the table's
//! calls, with the ABI's status for each failure. The status says why the call isn't valid, as
//! hv-spec's `explains` does, from the reason that the table reports.
use hv_abi_verus::diag::{PartitionStats, VpStats};
use hv_abi_verus::hypercall::{Status, status as code};
use hv_abi_verus::memory::{Access, access};
#[cfg(verus_only)]
use hv_hypercall::handler::RootCopy;
#[cfg(verus_only)]
use hv_hypercall::handler::spec::{partition_counted, perms, simple_failed};
use hv_hypercall::handler::{MemoryCalls, Model, PartitionCalls};
#[cfg(verus_only)]
use hv_shootdown::protocol::ShootdownProtocol;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::create;
#[cfg(verus_only)]
use hv_spec::hypercall::rep::rep_effect;
#[cfg(verus_only)]
use hv_spec::hypercall::{Call, Output, Rep, StatsScope, valid};
#[cfg(verus_only)]
use hv_spec::invariant::inv;
#[cfg(verus_only)]
use hv_spec::prim::{CpuId, VpRef};
use hv_spec::state::State;
#[cfg(verus_only)]
use hv_spec::state::TlbEntry;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::partition::o1::call;
use crate::partition::{Error, Partitions, Reason};
use crate::ports::{AddressSpace, Iommu, Rights, RootEpt, Shootdown, Vps};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
mod vp;

verus! {

/// The ABI status of failure `e`.
fn status(e: Error) -> (st: Status)
    ensures
        st == spec::status(e),
{
    match e {
        Error::Invalid(Reason::Partition) => code::INVALID_PARTITION_ID,
        Error::Invalid(Reason::State) => code::INVALID_PARTITION_STATE,
        Error::Invalid(Reason::Property) => code::UNKNOWN_PROPERTY,
        Error::Invalid(Reason::Value) => code::PROPERTY_VALUE_OUT_OF_RANGE,
        Error::Invalid(Reason::Feature) => code::FEATURE_UNAVAILABLE,
        Error::Invalid(Reason::Parameter) => code::INVALID_PARAMETER,
        Error::Invalid(Reason::InUse) => code::OBJECT_IN_USE,
        Error::Invalid(Reason::Access) => code::ACCESS_DENIED,
        Error::Invalid(Reason::NoResources) => code::NO_RESOURCES,
        Error::Invalid(Reason::VpIndex) => code::INVALID_VP_INDEX,
        Error::Invalid(Reason::VpState) => code::INVALID_VP_STATE,
        Error::Invalid(Reason::RegisterValue) => code::INVALID_REGISTER_VALUE,
        Error::Invalid(Reason::Cpuid) => code::CPUID_FEATURE_VALIDATION_ERROR,
        Error::Invalid(Reason::CpuidXsave) => code::CPUID_XSAVE_FEATURE_VALIDATION_ERROR,
        Error::Invalid(Reason::Buffer) => code::INSUFFICIENT_BUFFER,
        Error::InsufficientMemory => code::INSUFFICIENT_MEMORY,
    }
}

/// The rights that ABI access rights `a` grant.
fn rights_of(a: Access) -> (r: Rights)
    ensures
        r@ == perms(a),
{
    Rights {
        read: a.0 & access::READ.0 != 0,
        write: a.0 & access::WRITE.0 != 0,
        execute: a.0 & access::EXECUTE.0 != 0,
    }
}

/// The ABI access rights that grant rights `r`.
fn access_of(r: Rights) -> (a: Access)
    ensures
        perms(a) == r@,
{
    let read = if r.read {
        access::READ.0
    } else {
        0
    };
    let write = if r.write {
        access::WRITE.0
    } else {
        0
    };
    let execute = if r.execute {
        access::EXECUTE.0
    } else {
        0
    };
    proof {
        proofs::lemma_access(read, write, execute);
    }
    Access(read | write | execute)
}

/// Stops hv on this CPU for good, with the table locked: an IOMMU didn't drop in time what it
/// caches of the frames that the reps deposited, so DMA to them may not have ended, and no later
/// call may hand them out. The other CPUs stop at their next call that takes the lock.
#[verifier::exec_allows_no_decreases_clause]
#[allow(clippy::empty_loop, reason = "verified code has no spin-loop hint, and the CPU stops here")]
fn stop()
    ensures
        false,
{
    loop {
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Model for Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// The table copies nothing to the root's pages: hv's glue keeps that log.
    open spec fn copies(&self) -> Seq<RootCopy> {
        Seq::empty()
    }

    open spec fn refines(&self, s: State) -> bool {
        Partitions::refines(self, s)
    }

    open spec fn refines_reps(&self, s: State) -> bool {
        Partitions::refines_reps(self, s)
    }

    /// Some state of hv-shootdown's protocol meets T4's premises for `reads` (`caches_from`).
    open spec fn caches(&self, st: State, reads: spec_fn(CpuId) -> Set<TlbEntry>) -> bool {
        exists|s: ShootdownProtocol::State| self.caches_from(st, s, reads)
    }

    proof fn lemma_t4(&self, st: State, reads: spec_fn(CpuId) -> Set<TlbEntry>) {
        self.lemma_t4_caches(st, reads);
    }

    /// The table that the calls left is the one that they found, or keeps what the run loop's
    /// invariant needs of it: each partition still in it keeps its EPT's root and bounds, a
    /// history that grew by disciplined steps, its generations and its releases, and each new
    /// child is a later one (`o1::call::kept`, which holds of a table and itself too).
    open spec fn kept(&self, old: &Self) -> bool {
        *self == *old || call::kept(*self, *old)
    }

    proof fn lemma_kept_refl(&self) {
    }

    proof fn lemma_kept_trans(&self, mid: &Self, old: &Self) {
        if *self != *mid && *mid != *old {
            call::lemma_kept_trans(*self, *mid, *old);
        }
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> PartitionCalls for Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    fn create_partition(&mut self, pre: Ghost<State>, apic: bool) -> (r: (
        Result<u64, Status>,
        Ghost<State>,
    )) {
        let (r, post) = Partitions::create_partition(self, apic, pre);
        match r {
            Ok(id) => {
                proof {
                    proofs::lemma_pool_moves(create(pre@, id as nat, apic), post@);
                }
                (Ok(id), post)
            },
            Err(e) => {
                proof {
                    proofs::lemma_fails(pre@, Call::CreatePartition { apic }, e);
                }
                (Err(status(e)), post)
            },
        }
    }

    fn delete_partition(&mut self, pre: Ghost<State>, partition: u64) -> (r: (
        Result<(), Status>,
        Ghost<State>,
    )) {
        let (r, post) = Partitions::delete_partition(self, partition, pre);
        match r {
            Ok(()) => (Ok(()), post),
            Err(e) => {
                proof {
                    proofs::lemma_fails(
                        pre@,
                        Call::DeletePartition { partition: partition as nat },
                        e,
                    );
                }
                (Err(status(e)), post)
            },
        }
    }

    fn get_property(&self, _pre: Ghost<State>, partition: u64, property: u32) -> (r: Result<
        u64,
        Status,
    >) {
        proof {
            proofs::lemma_abi_properties();
        }
        let r = Partitions::get_property(self, partition, property);
        match r {
            Ok(value) => Ok(value),
            Err(e) => {
                proof {
                    proofs::lemma_fails(
                        _pre@,
                        Call::GetProperty { partition: partition as nat, prop: property as nat },
                        e,
                    );
                }
                Err(status(e))
            },
        }
    }

    fn set_property(&mut self, pre: Ghost<State>, partition: u64, property: u32, value: u64) -> (r:
        (Result<(), Status>, Ghost<State>)) {
        proof {
            proofs::lemma_abi_properties();
        }
        let (r, post) = Partitions::set_property(self, partition, property, value, pre);
        match r {
            Ok(()) => (Ok(()), post),
            Err(e) => {
                proof {
                    let call = Call::SetProperty {
                        partition: partition as nat,
                        prop: property as nat,
                        value: value as int,
                    };
                    proofs::lemma_fails(pre@, call, e);
                }
                (Err(status(e)), post)
            },
        }
    }

    fn finalize_partition(&mut self, pre: Ghost<State>, partition: u64) -> (r: (
        Result<(), Status>,
        Ghost<State>,
    )) {
        let (r, post) = Partitions::finalize_partition(self, partition, pre);
        match r {
            Ok(()) => (Ok(()), post),
            Err(e) => {
                proof {
                    proofs::lemma_fails(
                        pre@,
                        Call::FinalizePartition { partition: partition as nat },
                        e,
                    );
                }
                (Err(status(e)), post)
            },
        }
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> MemoryCalls for Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    fn begin_reps(&mut self, _s: Ghost<State>) {
        proof {
            self.lemma_begin_reps(_s@);
        }
    }

    fn end_reps(&mut self, _s: Ghost<State>) {
        if Partitions::end_reps(self).is_err() {
            stop();
        }
    }

    fn deposit(&mut self, pre: Ghost<State>, frame: u64) -> (r: (
        Result<(), Status>,
        Ghost<State>,
    )) {
        let (r, post) = Partitions::deposit_memory(self, frame, pre);
        match r {
            Ok(()) => (Ok(()), post),
            Err(e) => {
                proof {
                    proofs::lemma_rep_fails(pre@, Rep::Deposit { frame: frame as nat }, e);
                }
                (Err(status(e)), post)
            },
        }
    }

    fn withdraw(&mut self, pre: Ghost<State>) -> (r: (Result<u64, Status>, Ghost<State>)) {
        let (r, post) = Partitions::withdraw_memory(self, pre);
        match r {
            Ok(frame) => (Ok(frame), post),
            Err(e) => {
                proof {
                    proofs::lemma_rep_fails(pre@, Rep::Withdraw, e);
                }
                (Err(status(e)), post)
            },
        }
    }

    fn map_gpa(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
        gfn: u64,
        frame: u64,
        access: Access,
        large: bool,
    ) -> (r: (Result<(), Status>, Ghost<State>)) {
        proof {
            proofs::lemma_max_gfn();
        }
        let (r, post) = Partitions::map_gpa(
            self,
            partition,
            gfn,
            frame,
            rights_of(access),
            large,
            pre,
        );
        let ghost rep = Rep::MapGpa {
            partition: partition as nat,
            gfn: gfn as nat,
            frame: frame as nat,
            perms: perms(access),
            large,
        };
        match r {
            Ok(()) => {
                proof {
                    proofs::lemma_pool_moves(rep_effect(pre@, rep, Output::None), post@);
                }
                (Ok(()), post)
            },
            Err(e) => {
                proof {
                    if e is InsufficientMemory {
                        proofs::lemma_pool_moves(pre@, post@);
                    }
                    proofs::lemma_rep_fails(pre@, rep, e);
                }
                (Err(status(e)), post)
            },
        }
    }

    fn unmap_gpa(&mut self, pre: Ghost<State>, partition: u64, gfn: u64, large: bool) -> (r: (
        Result<(), Status>,
        Ghost<State>,
    )) {
        let (r, post) = Partitions::unmap_gpa(self, partition, gfn, large, pre);
        let ghost rep = Rep::UnmapGpa { partition: partition as nat, gfn: gfn as nat, large };
        match r {
            Ok(()) => {
                proof {
                    proofs::lemma_pool_moves(rep_effect(pre@, rep, Output::None), post@);
                }
                (Ok(()), post)
            },
            Err(e) => {
                proof {
                    proofs::lemma_rep_fails(pre@, rep, e);
                }
                (Err(status(e)), post)
            },
        }
    }

    fn protect_gpa(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
        gfn: u64,
        access: Access,
        large: bool,
    ) -> (r: (Result<(), Status>, Ghost<State>)) {
        let (r, post) = Partitions::protect_gpa(
            self,
            partition,
            gfn,
            rights_of(access),
            large,
            pre,
        );
        match r {
            Ok(()) => (Ok(()), post),
            Err(e) => {
                proof {
                    let rep = Rep::ProtectGpa {
                        partition: partition as nat,
                        gfn: gfn as nat,
                        perms: perms(access),
                        large,
                    };
                    proofs::lemma_rep_fails(pre@, rep, e);
                }
                (Err(status(e)), post)
            },
        }
    }

    fn query_gpa(&self, _pre: Ghost<State>, partition: u64, gfn: u64) -> (r: Result<
        Option<(u64, Access)>,
        Status,
    >) {
        match Partitions::query_gpa(self, partition, gfn) {
            Ok(Some((frame, rights))) => Ok(Some((frame, access_of(rights)))),
            Ok(None) => Ok(None),
            Err(e) => {
                proof {
                    let rep = Rep::QueryGpa { partition: partition as nat, gfn: gfn as nat };
                    proofs::lemma_rep_fails(_pre@, rep, e);
                }
                Err(status(e))
            },
        }
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The counters of child `partition`, for the Stats call, which count it in `pre`
    /// (`partition_counted`), or the status that says why it has none: it isn't a child.
    pub fn partition_stats(&self, Ghost(pre): Ghost<State>, partition: u64) -> (r: Result<
        PartitionStats,
        Status,
    >)
        requires
            self.refines(pre),
            inv(pre),
        ensures
            ({
                let call = Call::Stats {
                    scope: StatsScope::Partition { partition: partition as nat },
                };
                match r {
                    Ok(stats) => valid(pre, call) && partition_counted(
                        pre,
                        partition as nat,
                        stats,
                    ),
                    Err(status) => simple_failed(pre, pre, call, status),
                }
            }),
    {
        match self.partition_counts(partition) {
            Some(counts) => Ok(
                PartitionStats {
                    vps: counts.vps as u64,
                    mapped_pages: counts.mapped_pages,
                    pool_frames: counts.pool_frames,
                    empty_destinations: counts.empty_destinations,
                },
            ),
            None => {
                proof {
                    let scope = StatsScope::Partition { partition: partition as nat };
                    proofs::lemma_stats_fails(pre, scope, Reason::Partition);
                }
                Err(status(Error::Invalid(Reason::Partition)))
            },
        }
    }

    /// The counters of VP `vp` of child `partition`, for the Stats call, or the status that says
    /// why it has none: the partition isn't a child, or has no such VP.
    pub fn vp_stats(&self, pre: Ghost<State>, partition: u64, vp: u32) -> (r: Result<
        VpStats,
        Status,
    >)
        requires
            self.refines(pre@),
            inv(pre@),
        ensures
            ({
                let scope = StatsScope::Vp {
                    vp: VpRef { partition: partition as nat, index: vp as nat },
                };
                match r {
                    Ok(_) => valid(pre@, Call::Stats { scope }),
                    Err(status) => simple_failed(pre@, pre@, Call::Stats { scope }, status),
                }
            }),
    {
        match self.vp_counts(partition, vp, pre) {
            Ok(stats) => Ok(stats),
            Err(e) => {
                proof {
                    let scope = StatsScope::Vp {
                        vp: VpRef { partition: partition as nat, index: vp as nat },
                    };
                    // vp_counts fails only for a missing child or VP, so every status that this
                    // returns is one that hv-spec explains.
                    assert(e == Error::Invalid(Reason::Partition) || e == Error::Invalid(
                        Reason::VpIndex,
                    ));
                    if let Error::Invalid(reason) = e {
                        proofs::lemma_stats_fails(pre@, scope, reason);
                    }
                }
                Err(status(e))
            },
        }
    }
}

} // verus!
