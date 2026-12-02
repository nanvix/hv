// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The interfaces through which the dispatcher hands the calls to hv's components, one trait per
//! class, and the contracts that tie each call and each rep to its hv-spec transition.
//!
//! The dispatcher decodes the ABI's encodings and passes typed arguments; a component checks the
//! state's preconditions and performs the call. The components hold hv's state, and the
//! dispatcher holds the system's abstract state as ghost state: each operation takes the state
//! that the components refine before it, and returns the one they refine after it. An operation
//! may also move pool frames between free and a live partition's metadata, as hv-spec's pool
//! steps do (`spec`), but a withdraw rep's.

use vstd::prelude::*;

use hv_abi_verus::hypercall::Status;
use hv_abi_verus::memory::Access;
#[cfg(verus_only)]
use hv_spec::hypercall::{Call, Output, Rep};
#[cfg(verus_only)]
use hv_spec::invariant::inv;
use hv_spec::state::State;

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// hv's state, as the components that handle the calls hold it.
pub trait Model {
    /// The components' state refines abstract state `s` in the parts that they own, between
    /// calls. The root's VP registers, which a VMCALL's return changes, aren't among them.
    spec fn refines(&self, s: State) -> bool;

    /// The same while a rep call runs its reps, which may leave work for
    /// [`MemoryCalls::end_reps`], such as one TLB shootdown for every unmap rep.
    spec fn refines_reps(&self, s: State) -> bool;
}

/// The partition calls (class 0). Partitions are named by ID, as hv-abi's `PartitionId`.
pub trait PartitionCalls: Model {
    /// Creates a child in setup, and returns its ID.
    fn create_partition(&mut self, pre: Ghost<State>) -> (r: (Result<u64, Status>, Ghost<State>))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            match r.0 {
                Ok(id) => spec::simple_ok(
                    pre@,
                    r.1@,
                    Call::CreatePartition,
                    Output::Partition { id: id as nat },
                ),
                Err(status) => spec::simple_failed(pre@, r.1@, Call::CreatePartition, status),
            },
    ;

    /// Deletes child `partition`, which has no guest pages mapped and no VPs.
    fn delete_partition(&mut self, pre: Ghost<State>, partition: u64) -> (r: (
        Result<(), Status>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            ({
                let call = Call::DeletePartition { partition: partition as nat };
                match r.0 {
                    Ok(()) => spec::simple_ok(pre@, r.1@, call, Output::None),
                    Err(status) => spec::simple_failed(pre@, r.1@, call, status),
                }
            }),
    ;

    /// Reads property `property` of partition `partition`, the root included.
    fn get_property(&self, pre: Ghost<State>, partition: u64, property: u32) -> (r: Result<
        u64,
        Status,
    >)
        requires
            self.refines(pre@),
            inv(pre@),
        ensures
            ({
                let call = Call::GetProperty { partition: partition as nat, prop: property as nat };
                match r {
                    Ok(value) => spec::simple_ok(
                        pre@,
                        pre@,
                        call,
                        Output::Value { value: value as int },
                    ),
                    Err(status) => spec::simple_failed(pre@, pre@, call, status),
                }
            }),
    ;

    /// Writes property `property` of child `partition`, in setup.
    fn set_property(&mut self, pre: Ghost<State>, partition: u64, property: u32, value: u64) -> (r:
        (Result<(), Status>, Ghost<State>))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            ({
                let call = Call::SetProperty {
                    partition: partition as nat,
                    prop: property as nat,
                    value: value as int,
                };
                match r.0 {
                    Ok(()) => spec::simple_ok(pre@, r.1@, call, Output::None),
                    Err(status) => spec::simple_failed(pre@, r.1@, call, status),
                }
            }),
    ;

    /// Ends the setup of child `partition`.
    fn finalize_partition(&mut self, pre: Ghost<State>, partition: u64) -> (r: (
        Result<(), Status>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            ({
                let call = Call::FinalizePartition { partition: partition as nat };
                match r.0 {
                    Ok(()) => spec::simple_ok(pre@, r.1@, call, Output::None),
                    Err(status) => spec::simple_failed(pre@, r.1@, call, status),
                }
            }),
    ;
}

/// The memory calls' reps (class 1). Frames and guest pages are named by page number.
pub trait MemoryCalls: Model {
    /// Starts the reps of one execution of a rep call.
    fn begin_reps(&mut self, s: Ghost<State>)
        requires
            old(self).refines(s@),
            inv(s@),
        ensures
            final(self).refines_reps(s@),
    ;

    /// Ends the reps of one execution of a rep call, before hv returns to the root: the work that
    /// the reps left, such as the invalidation of the translations that they removed, is done.
    fn end_reps(&mut self, s: Ghost<State>)
        requires
            old(self).refines_reps(s@),
            inv(s@),
        ensures
            final(self).refines(s@),
    ;

    /// Moves root frame `frame` into hv's pool.
    fn deposit(&mut self, pre: Ghost<State>, frame: u64) -> (r: (Result<(), Status>, Ghost<State>))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
            ({
                let rep = Rep::Deposit { frame: frame as nat };
                match r.0 {
                    Ok(()) => spec::rep_ok(pre@, r.1@, rep, Output::None),
                    Err(status) => spec::rep_failed(pre@, r.1@, rep, status),
                }
            }),
    ;

    /// Returns a free pool frame of hv's choosing to the root.
    fn withdraw(&mut self, pre: Ghost<State>) -> (r: (Result<u64, Status>, Ghost<State>))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
            match r.0 {
                Ok(frame) => spec::rep_ok(
                    pre@,
                    r.1@,
                    Rep::Withdraw,
                    Output::Frame { frame: frame as nat },
                ),
                Err(status) => spec::rep_failed(pre@, r.1@, Rep::Withdraw, status),
            },
    ;

    /// Maps guest page `gfn` of child `partition` to root frame `frame`, with rights `access`,
    /// which set no reserved bit; with `large`, the large page from guest page `gfn` to the one
    /// from root frame `frame`.
    fn map_gpa(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
        gfn: u64,
        frame: u64,
        access: Access,
        large: bool,
    ) -> (r: (Result<(), Status>, Ghost<State>))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
            ({
                let rep = Rep::MapGpa {
                    partition: partition as nat,
                    gfn: gfn as nat,
                    frame: frame as nat,
                    perms: spec::perms(access),
                    large,
                };
                match r.0 {
                    Ok(()) => spec::rep_ok(pre@, r.1@, rep, Output::None),
                    Err(status) => spec::rep_failed(pre@, r.1@, rep, status),
                }
            }),
    ;

    /// Unmaps guest page `gfn` of child `partition`, if it's mapped; with `large`, every guest
    /// page that is mapped in the large page from guest page `gfn`.
    fn unmap_gpa(&mut self, pre: Ghost<State>, partition: u64, gfn: u64, large: bool) -> (r: (
        Result<(), Status>,
        Ghost<State>,
    ))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
            ({
                let rep = Rep::UnmapGpa { partition: partition as nat, gfn: gfn as nat, large };
                match r.0 {
                    Ok(()) => spec::rep_ok(pre@, r.1@, rep, Output::None),
                    Err(status) => spec::rep_failed(pre@, r.1@, rep, status),
                }
            }),
    ;

    /// Sets the rights of guest page `gfn` of child `partition` to `access`, which sets no
    /// reserved bit; with `large`, those of the large page from guest page `gfn`.
    fn protect_gpa(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
        gfn: u64,
        access: Access,
        large: bool,
    ) -> (r: (Result<(), Status>, Ghost<State>))
        requires
            old(self).refines_reps(pre@),
            inv(pre@),
        ensures
            final(self).refines_reps(r.1@),
            ({
                let rep = Rep::ProtectGpa {
                    partition: partition as nat,
                    gfn: gfn as nat,
                    perms: spec::perms(access),
                    large,
                };
                match r.0 {
                    Ok(()) => spec::rep_ok(pre@, r.1@, rep, Output::None),
                    Err(status) => spec::rep_failed(pre@, r.1@, rep, status),
                }
            }),
    ;

    /// The translation of guest page `gfn` of partition `partition`, the root included: the root
    /// frame and its rights, or `None` if the page isn't mapped.
    fn query_gpa(&self, pre: Ghost<State>, partition: u64, gfn: u64) -> (r: Result<
        Option<(u64, Access)>,
        Status,
    >)
        requires
            self.refines_reps(pre@),
            inv(pre@),
        ensures
            ({
                let rep = Rep::QueryGpa { partition: partition as nat, gfn: gfn as nat };
                match r {
                    Ok(m) => spec::rep_ok(
                        pre@,
                        pre@,
                        rep,
                        Output::Mapping { mapping: spec::mapping(m) },
                    ),
                    Err(status) => spec::rep_failed(pre@, pre@, rep, status),
                }
            }),
    ;
}

} // verus!
