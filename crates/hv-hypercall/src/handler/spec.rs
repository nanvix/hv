// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the components' handling of a call or a rep does, in hv-spec's terms: the shapes that
//! hv-spec's `simple` and `rep_call` relations expect of each operation, up to the pool moves that
//! the components make as they work (hv-spec's `env::pool_moves`), such as a map rep's taking a
//! pool frame for an EPT table. A withdraw rep makes none: it returns a free pool frame, and pool
//! moves change which frames are free.

use vstd::prelude::*;

use hv_abi_verus::diag::{FrameStats, HvStats, PartitionStats};
use hv_abi_verus::hypercall::Status;
use hv_abi_verus::memory::Access;
use hv_spec::abi::decode::{Inputs, decode};
use hv_spec::env::pool_moves;
use hv_spec::hypercall::interrupt::scan;
use hv_spec::hypercall::rep::{rep_effect, rep_needs_memory, rep_valid};
use hv_spec::hypercall::{
    Call, Output, Rep, effect, explains, needs_memory, output, rep_explains, valid,
};
use hv_spec::prim::{Frame, Mapping, PartitionId, Perms, ROOT, VpIndex};
use hv_spec::state::{FrameState, State};
use hv_spec::system::lock::runs_lag;

use super::{Holds, VpCallResult};
use crate::call::spec::{simple_ran, simple_wrote};
use crate::result;
use crate::vmcall::VmcallRegs;
use crate::vmcall::spec::{scan_ran, simple_outcome};

verus! {

/// Holds `h` as hv-spec's.
pub open spec fn model(h: Holds) -> Map<VpIndex, scan::Hold> {
    Map::new(
        h.dom(),
        |i: VpIndex| scan::Hold { at: h[i].at, before: h[i].before, after: h[i].after },
    )
}

/// The VP call of the VMCALL with registers `regs` and hv's copy of its input page `input`, from
/// CPU `cpu`, which returned `r` (as `VpCalls::vp_call` returns it) and left `output` in hv's
/// output buffer, ran as one call, with no holds: as hv-spec decodes it in the state that it ran
/// in, from there to the state after it, which is the components' state after it, or which that
/// state lags behind only in the VPs that other CPUs run, as the components last saw them, while it
/// keeps the invariant (hv-spec's `system::lock::runs_lag`), and `output` holds its output as
/// hv-spec encodes it. It's opaque, as `vp_scanned` is.
#[verifier::opaque]
pub open spec fn vp_single(
    cpu: nat,
    regs: VmcallRegs,
    input: Seq<u8>,
    output: Seq<u8>,
    r: VpCallResult,
) -> bool {
    &&& r.6@.dom().is_empty()
    &&& r.5@ == r.2@ || runs_lag(r.2@, r.5@, cpu)
    &&& exists|i: Inputs|
        {
            &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8
            &&& i.page == input
            &&& simple_ran(r.4@, r.5@, #[trigger] decode(r.4@, i), r.0, r.3@)
            &&& simple_wrote(r.4@, i, decode(r.4@, i), r.0, r.3@, output, r.1 as nat)
        }
}

/// The VP call of the VMCALL with registers `regs` and hv's copy of its input page `input`, from
/// CPU `cpu`, which returned `r` (as `VpCalls::vp_call` returns it) and left `output` in hv's output
/// buffer, is a finalized child's AssertVirtualInterrupt (0303h) as hv-spec decodes it in the state
/// that it ran in: hv-spec's execution of it with the holds that it returned
/// (`vmcall::spec::scan_ran`), from that state to the state after it, before hv returns to the
/// root, from where other CPUs' runs reach the components' state after it, and `output` holds its
/// output as hv-spec encodes it. It's opaque, so that the calls that don't scan carry it whole.
#[verifier::opaque]
pub open spec fn vp_scanned(
    cpu: nat,
    regs: VmcallRegs,
    input: Seq<u8>,
    output: Seq<u8>,
    r: VpCallResult,
) -> bool {
    exists|i: Inputs|
        {
            &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8
            &&& i.page == input
            &&& scan_ran(
                r.4@,
                r.5@,
                r.2@,
                cpu,
                #[trigger] decode(r.4@, i),
                simple_outcome(r.0, r.3@),
                model(r.6@),
            )
            &&& simple_wrote(r.4@, i, decode(r.4@, i), r.0, r.3@, output, r.1 as nat)
        }
}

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

/// The children of `s`: what Stats' hv scope counts as its partitions.
pub open spec fn children(s: State) -> Set<PartitionId> {
    s.partitions.dom().filter(|p: PartitionId| p != ROOT)
}

/// The frames of `s` that have owner `st`.
pub open spec fn owned(s: State, st: FrameState) -> Set<Frame> {
    s.frames.dom().filter(|f: Frame| s.frames[f] == st)
}

/// The pool frames of `s`: hv's frames that the root deposited.
pub open spec fn pool(s: State) -> Set<Frame> {
    s.frames.dom().filter(|f: Frame| s.frames[f] is HvPool)
}

/// The pool frames of `s` that hold metadata.
pub open spec fn used(s: State) -> Set<Frame> {
    s.frames.dom().filter(|f: Frame| s.frames[f] is HvPool && s.frames[f]->user is Some)
}

/// The root's frames of `s` that a child also maps.
pub open spec fn shared(s: State) -> Set<Frame> {
    s.frames.dom().filter(|f: Frame| s.frames[f] is Shared)
}

/// hv's counters `stats` count `s`: its children, and its pool frames, all of them and the free
/// ones. hv-spec leaves the log's byte count open.
pub open spec fn hv_counted(s: State, stats: HvStats) -> bool {
    &&& stats.partitions == children(s).len()
    &&& stats.pool_frames == pool(s).len()
    &&& stats.pool_free == owned(s, FrameState::HvPool { user: None }).len()
}

/// Child `p`'s counters `stats` count it in `s`: its VPs, the guest frames that it maps, and the
/// pool frames that hold its metadata. The interrupts that named no VP of it, which any CPU counts
/// without the table's lock, have no ghost count to equal.
pub open spec fn partition_counted(s: State, p: PartitionId, stats: PartitionStats) -> bool {
    &&& stats.vps == s.partitions[p].vps.len()
    &&& stats.mapped_pages == s.aspace(p).len()
    &&& stats.pool_frames == owned(s, FrameState::HvPool { user: Some(p) }).len()
}

/// The census `stats` counts `s`'s frames by owner.
pub open spec fn frames_counted(s: State, stats: FrameStats) -> bool {
    &&& stats.frames == s.frames.dom().len()
    &&& stats.hv == owned(s, FrameState::Hv).len()
    &&& stats.root == owned(s, FrameState::Root).len()
    &&& stats.shared == shared(s).len()
    &&& stats.pool_free == owned(s, FrameState::HvPool { user: None }).len()
    &&& stats.pool_used == used(s).len()
    &&& stats.reserved == owned(s, FrameState::Reserved).len()
}

} // verus!
