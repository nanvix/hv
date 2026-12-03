// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the components' handling of a call or a rep does, in hv-spec's terms: the shapes that
//! hv-spec's `simple` and `rep_call` relations expect of each operation, up to the pool moves that
//! the components make as they work (hv-spec's `env::pool_moves`), such as a map rep's taking a
//! pool frame for an EPT table. A withdraw rep makes none: it returns a free pool frame, and pool
//! moves change which frames are free.

use vstd::prelude::*;

use hv_abi_verus::hypercall::Status;
use hv_abi_verus::memory::Access;
use hv_spec::env::pool_moves;
use hv_spec::hypercall::rep::{rep_effect, rep_needs_memory, rep_valid};
use hv_spec::hypercall::{
    Call, Output, Rep, effect, explains, needs_memory, output, rep_explains, valid,
};
use hv_spec::prim::{Frame, Mapping, Perms};
use hv_spec::state::State;

use crate::result;

verus! {

/// Simple call `call` succeeds from `pre` with output `out`, ending in `post`. A simple call's
/// effect depends on the calling CPU and the VMCALL's length only for DispatchVp, which no
/// component handles.
pub open spec fn simple_ok(pre: State, post: State, call: Call, out: Output) -> bool {
    &&& valid(pre, call)
    &&& output(pre, call, out)
    &&& pool_moves(effect(pre, 0, call, out, 0), post)
}

/// Simple call `call` fails in `s` with ABI status `status`: it isn't valid and `status` says
/// why, or it is valid but needs more hv memory.
pub open spec fn simple_fails(s: State, call: Call, status: Status) -> bool {
    match result::spec::status(status) {
        hv_spec::hypercall::Status::Success => false,
        hv_spec::hypercall::Status::Invalid { code } => !valid(s, call) && explains(s, call, code),
        hv_spec::hypercall::Status::InsufficientMemory => valid(s, call) && needs_memory(call),
    }
}

/// Simple call `call` fails from `pre` with ABI status `status`, ending in `post`.
pub open spec fn simple_failed(pre: State, post: State, call: Call, status: Status) -> bool {
    &&& simple_fails(pre, call, status)
    &&& pool_moves(pre, post)
}

/// Rep `r` succeeds from `pre` with output `out`, ending in `post`.
pub open spec fn rep_ok(pre: State, post: State, r: Rep, out: Output) -> bool {
    &&& hv_spec::hypercall::rep::rep_ok(pre, r, out)
    &&& pool_moves(rep_effect(pre, r, out), post)
    &&& r is Withdraw ==> post == rep_effect(pre, r, out)
}

/// Rep `r` fails in `s` with ABI status `status`.
pub open spec fn rep_fails(s: State, r: Rep, status: Status) -> bool {
    match result::spec::status(status) {
        hv_spec::hypercall::Status::Success => false,
        hv_spec::hypercall::Status::Invalid { code } => !rep_valid(s, r) && rep_explains(
            s,
            r,
            code,
        ),
        hv_spec::hypercall::Status::InsufficientMemory => rep_valid(s, r) && rep_needs_memory(r),
    }
}

/// Rep `r` fails from `pre` with ABI status `status`, ending in `post`.
pub open spec fn rep_failed(pre: State, post: State, r: Rep, status: Status) -> bool {
    &&& rep_fails(pre, r, status)
    &&& pool_moves(pre, post)
    &&& r is Withdraw ==> post == pre
}

/// The rights of ABI access rights `a`.
pub open spec fn perms(a: Access) -> Perms {
    hv_spec::abi::decode::memory::perms(a.0)
}

/// The translation that a component reports for a guest page: a root frame and its rights.
pub open spec fn mapping(m: Option<(u64, Access)>) -> Option<Mapping> {
    match m {
        Some((frame, a)) => Some(Mapping { frame: frame as Frame, perms: perms(a) }),
        None => None,
    }
}

/// Control word `rcx` names a VP call but DispatchVp, or a translation and event call, or a
/// policy call (classes 2 to 4).
pub open spec fn vp_class(rcx: u64) -> bool {
    let code = hv_spec::abi::code(rcx as nat);
    &&& 2 <= code / 0x100 <= 4
    &&& code != hv_abi_verus::vp::call_code::DISPATCH_VP.0
}

/// A read of hv's log `log` (its kept bytes and the number of bytes ever logged) from stream
/// position `position` into `before[at..]` returned `r` (the next position, the bytes lost, and
/// the length) and left `after`: the bytes from `position` clamped to the kept ones, as many as
/// fit (`hv_console::ring::LogRing::read`).
pub open spec fn log_read(
    log: (Seq<u8>, u64),
    position: u64,
    before: Seq<u8>,
    at: nat,
    after: Seq<u8>,
    r: (u64, u64, usize),
) -> bool {
    let (kept, written) = log;
    let oldest = written - kept.len();
    let first = if position < oldest {
        oldest
    } else if position > written {
        written as int
    } else {
        position as int
    };
    let (next, lost, length) = r;
    &&& kept.len() <= written
    &&& length == vstd::math::min(written - first, before.len() - at)
    &&& next == first + length
    &&& lost == if position < first {
        first - position
    } else {
        0
    }
    &&& after == before.take(at as int) + kept.subrange(first - oldest, first - oldest + length)
        + before.skip(at + length)
}

} // verus!
