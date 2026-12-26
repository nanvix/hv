// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How a simple call ran, and what it wrote, in hv-spec's terms.

use vstd::prelude::*;

use hv_abi_verus::diag::{EXIT_OTHER, stats_scope};
use hv_abi_verus::hypercall::{Status, status};
use hv_spec::abi::decode::{Inputs, diag, le_u32, le_u64};
use hv_spec::abi::encode::{failure_output_page, output_page};
use hv_spec::hypercall::{Hypercall, Output, valid};
use hv_spec::state::{FrameState, State};

use crate::handler::spec::{
    children, log_read, owned, pool, shared, simple_failed, simple_ok, used,
};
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

/// Stats with control word `rcx` and input page `input` ran in state `s` as hv-spec has it, with
/// status `st` and output `out` (`simple_ran`, `simple_wrote`). That says nothing of hv's output
/// buffer `page`, or of the `length` that hv copies from it: hv-spec leaves Stats' output open, and
/// the counts are in `stats_output`. It's opaque, so that `call::diag::stats`, which proves the
/// counts, carries it whole: `call::diag::proofs::lemma_stats_ran` proves it.
#[verifier::opaque]
pub(super) open spec fn stats_ran(
    s: State,
    rcx: u64,
    input: Seq<u8>,
    st: Status,
    out: Output,
    page: Seq<u8>,
    length: nat,
) -> bool {
    forall|i: Inputs|
        i.rcx == rcx && i.page == input ==> {
            &&& simple_ran(s, s, #[trigger] diag::decode(i), st, out)
            &&& simple_wrote(s, i, diag::decode(i), st, out, page, length)
        }
}

/// Status `st` is hv-spec's for Stats with control word `rcx` and input page `input` in state `s`,
/// whatever the call's other inputs are.
pub(super) open spec fn stats_answered(s: State, rcx: u64, input: Seq<u8>, st: Status) -> bool {
    match diag::decode(Inputs { rcx: rcx as nat, page: input, ..arbitrary() }) {
        Hypercall::Simple { call } => if st == status::SUCCESS {
            valid(s, call)
        } else {
            simple_failed(s, s, call, st)
        },
        _ => st == status::INVALID_PARAMETER,
    }
}

/// Stats' output `out` and its `length`, for input page `input` in state `s`: the length of the
/// scope's layout, and the counts that the components take from `s` (`handler::spec::hv_counted`,
/// `partition_counted`, and `frames_counted`) at its start. hv-spec leaves Stats' outputs open,
/// and so does this for the log's byte count, the interrupts that named no VP, the VPs' counters,
/// and the VM exits, which no ghost state counts.
pub open spec fn stats_output(s: State, input: Seq<u8>, out: Seq<u8>, length: nat) -> bool {
    let (partition, index, scope) = (le_u64(input, 0), le_u32(input, 8), le_u32(input, 12));
    let p = partition as nat;
    if scope == stats_scope::HV.0 && partition == 0 && index == 0 {
        &&& length == 32
        &&& out.take(24) == le_bytes(children(s).len() as u64) + le_bytes(pool(s).len() as u64)
            + le_bytes(owned(s, FrameState::HvPool { user: None }).len() as u64)
    } else if scope == stats_scope::PARTITION.0 && index == 0 {
        &&& length == 32
        &&& out.take(24) == le_bytes(s.partitions[p].vps.len() as u64) + le_bytes(
            s.aspace(p).len() as u64,
        ) + le_bytes(owned(s, FrameState::HvPool { user: Some(p) }).len() as u64)
    } else if scope == stats_scope::VP.0 {
        length == 32
    } else if scope == stats_scope::EXITS.0 && partition == 0 && index == 0 {
        length == 16 * (EXIT_OTHER + 1)
    } else if scope == stats_scope::FRAMES.0 && partition == 0 && index == 0 {
        &&& length == 56
        &&& out.take(56) == le_bytes(s.frames.dom().len() as u64) + le_bytes(
            owned(s, FrameState::Hv).len() as u64,
        ) + le_bytes(owned(s, FrameState::Root).len() as u64) + le_bytes(shared(s).len() as u64)
            + le_bytes(owned(s, FrameState::HvPool { user: None }).len() as u64) + le_bytes(
            used(s).len() as u64,
        ) + le_bytes(owned(s, FrameState::Reserved).len() as u64)
    } else {
        true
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
