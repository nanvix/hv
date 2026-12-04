// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How a simple call ran, and what it wrote, in hv-spec's terms.

use vstd::prelude::*;

use hv_abi_verus::hypercall::{Status, status};
use hv_spec::abi::decode::Inputs;
use hv_spec::abi::encode::{failure_output_page, output_page};
use hv_spec::hypercall::{Hypercall, Output};
use hv_spec::state::State;

use crate::handler::spec::{log_read, simple_failed, simple_ok};
use crate::page::spec::le_bytes;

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

/// hv's output buffer `page` starts with hv-spec's encoding of output `out` of simple call `hc`,
/// decoded from inputs `i` in state `s`, if it returned success `st`, or with what its failure
/// writes if it's malformed (`abi::encode::failure_output_page`), within the `length` bytes that hv
/// copies to the root's output page (`abi::encode::output_page`). The outputs that the model leaves
/// open, LogRead's and Stats' among them, have no bytes there.
pub open spec fn simple_wrote(
    s: State,
    i: Inputs,
    hc: Hypercall,
    st: Status,
    out: Output,
    page: Seq<u8>,
    length: nat,
) -> bool {
    match hc {
        Hypercall::Simple { call } => st.0 == status::SUCCESS.0 ==> {
            let bytes = output_page(s, i, call, out);
            bytes.len() <= length && page.take(bytes.len() as int) =~= bytes
        },
        Hypercall::Malformed { start: _, code } => {
            let bytes = failure_output_page(s, i, code);
            bytes.len() <= length && page.take(bytes.len() as int) =~= bytes
        },
        Hypercall::Rep { .. } => true,
    }
}

/// hv's output buffer went from `before` to `after` with LogRead's output for a read of hv's log
/// `log` from stream position `position`: the header (the next position, the bytes lost, and the
/// length) and then the bytes read, as `handler::spec::log_read` says. hv copies `length` bytes of
/// it to the root's output page: the header and the bytes read.
pub open spec fn log_output(
    log: (Seq<u8>, u64),
    position: u64,
    before: Seq<u8>,
    after: Seq<u8>,
    length: nat,
) -> bool {
    exists|read: Seq<u8>, r: (u64, u64, usize)|
        {
            &&& #[trigger] log_read(log, position, before, 24, read, r)
            &&& after == le_bytes(r.0) + le_bytes(r.1) + le_bytes(r.2 as u64) + read.skip(24)
            &&& length == 24 + r.2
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
