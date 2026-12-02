// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How a simple call ran, in hv-spec's terms.

use vstd::prelude::*;

use hv_abi_verus::hypercall::{Status, status};
use hv_spec::hypercall::{Hypercall, Output};
use hv_spec::state::State;

use crate::handler::spec::{simple_failed, simple_ok};

verus! {

/// Hypercall `hc`, simple or malformed, ran from `pre` to `post` with status `s` and, if it
/// succeeded, output `out`. A malformed simple call fails with its status, an invalid one, and
/// changes nothing. DispatchVp, which the world switch runs, isn't among these calls.
pub open spec fn simple_ran(
    pre: State,
    post: State,
    hc: Hypercall,
    s: Status,
    out: Output,
) -> bool {
    match hc {
        Hypercall::Malformed { start, code } => {
            &&& start == 0
            &&& s.0 == code
            &&& s.0 != status::SUCCESS.0 && s.0 != status::INSUFFICIENT_MEMORY.0
            &&& post == pre
        },
        Hypercall::Simple { call } => !(call is DispatchVp) && if s.0 == status::SUCCESS.0 {
            simple_ok(pre, post, call, out)
        } else {
            simple_failed(pre, post, call, s)
        },
        Hypercall::Rep { .. } => false,
    }
}

/// The value that a call with output `out` writes at the start of the output page: a new
/// child's ID, or a property's value.
pub open spec fn value(out: Output) -> u64 {
    match out {
        Output::Partition { id } => id as u64,
        Output::Value { value } => value as u64,
        _ => 0,
    }
}

} // verus!
