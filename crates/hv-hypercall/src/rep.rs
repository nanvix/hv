// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Rep calls (docs/abi.md, "Rep calls"): a memory call's reps, the time bound of one execution of
//! a rep call, and what a run of reps does in hv-spec's terms.

use vstd::prelude::*;

use hv_abi_verus::memory::Access;

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// The time bound of one execution of a rep call: a deadline, which the root's exit sets.
pub trait Clock {
    /// The deadline had passed at the last check.
    spec fn passed(&self) -> bool;

    /// Checks whether the deadline has passed. Once it has, it stays passed.
    fn expired(&mut self) -> (expired: bool)
        ensures
            expired == final(self).passed(),
            old(self).passed() ==> final(self).passed(),
    ;
}

/// A memory call's reps, with the inputs that the call's header gives every rep. Rep `i` names
/// guest page `first + i`, or with `large` the large page from guest page `first + 512 i`, and the
/// root frame in input element `i` for the calls that take one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reps {
    Deposit,
    /// Withdraws pool frames, and names them in the output's elements.
    Withdraw,
    Map { partition: u64, first: u64, access: Access, large: bool },
    Unmap { partition: u64, first: u64, large: bool },
    Protect { partition: u64, first: u64, access: Access, large: bool },
    /// Reads the guest pages' translations into the output's elements.
    Query { partition: u64, first: u64 },
}

/// One execution of a rep call: its reps, its rep count, and the rep that it starts from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RepCall {
    pub reps: Reps,
    pub count: u16,
    pub start: u16,
}

impl Reps {
    /// The call's output page holds one element per rep.
    #[verifier::when_used_as_spec(spec_has_output)]
    pub fn has_output(self) -> (output: bool)
        ensures
            output == self.spec_has_output(),
    {
        matches!(self, Reps::Withdraw | Reps::Query { .. })
    }

    pub open spec fn spec_has_output(self) -> bool {
        self is Withdraw || self is Query
    }
}

} // verus!
