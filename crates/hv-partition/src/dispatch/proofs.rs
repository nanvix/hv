// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_hypercall::handler::spec::simple_fails;
use hv_spec::hypercall::partition::{default_props, property_valid};
use hv_spec::hypercall::{Call, explains, needs_memory, valid};
use hv_spec::state::State;
use vstd::prelude::*;

use super::spec::{refused, status};
use crate::partition::Error;
use crate::partition::spec::abi_properties;

verus! {

/// The table's pool moves are hv-spec's.
pub(super) proof fn lemma_pool_moves(pre: State, post: State)
    requires
        crate::partition::spec::pool_moves(pre, post),
    ensures
        hv_spec::env::pool_moves(pre, post),
{
}

/// hv-spec's ABI fixes the partitions' properties as the table's calls take them.
pub(super) proof fn lemma_abi_properties()
    ensures
        abi_properties(),
{
    reveal(default_props);
    reveal(property_valid);
}

/// A partition call that the table refuses fails as hv-spec says, with the status of its
/// failure: an invalid call with the status of the precondition that the reason names, or a
/// valid one that needs hv memory.
pub(super) proof fn lemma_fails(s: State, call: Call, e: Error)
    requires
        match e {
            Error::Invalid(reason) => !valid(s, call) && refused(s, call, reason),
            Error::InsufficientMemory => valid(s, call) && needs_memory(call),
        },
    ensures
        simple_fails(s, call, status(e)),
{
    reveal(explains);
}

} // verus!
