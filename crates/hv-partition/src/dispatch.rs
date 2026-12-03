// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition calls as hv's dispatcher hands them over (hv-hypercall's `PartitionCalls`): the
//! table's calls, with the ABI's status for each failure. The status says why the call isn't
//! valid, as hv-spec's `explains` does, from the reason that the table reports.

use hv_abi_verus::hypercall::{Status, status as code};
use hv_hypercall::handler::{Model, PartitionCalls};
#[cfg(verus_only)]
use hv_shootdown::protocol::ShootdownProtocol;
#[cfg(verus_only)]
use hv_spec::hypercall::Call;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::create;
#[cfg(verus_only)]
use hv_spec::prim::CpuId;
use hv_spec::state::State;
#[cfg(verus_only)]
use hv_spec::state::TlbEntry;
use vstd::prelude::*;

use crate::partition::{Error, Partitions, Reason};
use crate::ports::{AddressSpace, Iommu, RootEpt, Shootdown, Vps};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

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
        Error::Invalid(Reason::Parameter) => code::INVALID_PARAMETER,
        Error::Invalid(Reason::InUse) => code::OBJECT_IN_USE,
        Error::Invalid(Reason::Access) => code::ACCESS_DENIED,
        Error::Invalid(Reason::NoResources) => code::NO_RESOURCES,
        Error::Invalid(Reason::VpIndex) => code::INVALID_VP_INDEX,
        Error::Invalid(Reason::VpState) => code::INVALID_VP_STATE,
        Error::Invalid(Reason::RegisterValue) => code::INVALID_REGISTER_VALUE,
        Error::InsufficientMemory => code::INSUFFICIENT_MEMORY,
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Model for Partitions<
    A,
    S,
    E,
    I,
    V,
> {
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
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> PartitionCalls for Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    fn create_partition(&mut self, pre: Ghost<State>) -> (r: (Result<u64, Status>, Ghost<State>)) {
        let (r, post) = Partitions::create_partition(self, pre);
        match r {
            Ok(id) => {
                proof {
                    proofs::lemma_pool_moves(create(pre@, id as nat), post@);
                }
                (Ok(id), post)
            },
            Err(e) => {
                proof {
                    proofs::lemma_fails(pre@, Call::CreatePartition, e);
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

} // verus!
