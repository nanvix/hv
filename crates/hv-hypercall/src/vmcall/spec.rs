// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What one execution of the root's VMCALL did, in hv-spec's terms, and how hv returns to the
//! root.

use vstd::prelude::*;

use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::register::register_name;
use hv_spec::abi;
use hv_spec::abi::encode::{failure_output_page, output_page, rep_element};
use hv_spec::env::{self, pool_moves};
use hv_spec::hypercall::interrupt::scan::Hold;
use hv_spec::hypercall::interrupt::scan::spec::execution;
use hv_spec::hypercall::rep::{after_reps, rep_needs_memory, rep_valid, reps_succeed};
use hv_spec::hypercall::{
    Hypercall, Outcome, Output, Status, effect, explains, needs_memory, output, rep_explains,
    returned, root_caller, valid,
};
use hv_spec::prim::{CpuId, Regs, VpIndex};
use hv_spec::state::{Cpu, State, TlbEntry};
use hv_spec::system::lock::{guarded_alike, runs_settle};

use super::{Return, VmcallRegs};
use crate::control::{Decoded, Form};
use crate::handler::{Model, RootCopy, RootPages};

verus! {

/// Hypercall `hc` ran from `pre` with `outcome`, leaving `post` before hv returns to the root:
/// hv-spec's `hypercall::hypercall`, without the conditions on the calling CPU and without the
/// root's registers, which the return changes (`proofs::lemma_hypercall`). DispatchVp is the world
/// switch's. It's opaque, so that the dispatcher's functions carry it whole; the lemmas that build
/// or use it reveal it.
#[verifier::opaque]
pub open spec fn ran(pre: State, post: State, hc: Hypercall, outcome: Outcome) -> bool {
    let out = outcome.out;
    match hc {
        Hypercall::Simple { call } => {
            &&& !(call is DispatchVp)
            &&& outcome.reps == 0
            &&& match outcome.status {
                Some(Status::Success) => {
                    &&& valid(pre, call)
                    &&& out.len() == 1
                    &&& output(pre, call, out[0])
                    &&& post == effect(pre, 0, call, out[0], 0)
                },
                Some(Status::Invalid { code }) => {
                    &&& !valid(pre, call)
                    &&& explains(pre, call, code)
                    &&& out.len() == 0
                    &&& post == pre
                },
                Some(Status::InsufficientMemory) => {
                    &&& valid(pre, call)
                    &&& needs_memory(call)
                    &&& out.len() == 0
                    &&& post == pre
                },
                None => false,
            }
        },
        Hypercall::Rep { reps, start } => {
            let end = outcome.reps;
            &&& start + out.len() == end
            &&& reps_succeed(pre, reps, out, start, end)
            &&& post == after_reps(pre, reps, out, start, end)
            &&& match outcome.status {
                None => start < end < reps.len(),
                Some(Status::Success) => end == reps.len(),
                Some(Status::Invalid { code }) => {
                    &&& end < reps.len()
                    &&& !rep_valid(post, reps[end as int])
                    &&& rep_explains(post, reps[end as int], code)
                },
                Some(Status::InsufficientMemory) => {
                    &&& end < reps.len()
                    &&& rep_valid(post, reps[end as int])
                    &&& rep_needs_memory(reps[end as int])
                },
            }
        },
        Hypercall::Malformed { start, code } => {
            &&& outcome.status == Some(Status::Invalid { code })
            &&& outcome.reps == start
            &&& out.len() == 0
            &&& post == pre
        },
    }
}

/// Hypercall `hc` from CPU `cpu`, a finalized child's AssertVirtualInterrupt (0303h), ran from
/// `pre` with `outcome` to `end`, before hv returns to the root, with its receivers' holds
/// `holds`: if `cpu` runs the root at CPL 0 in `pre` (`hv_spec::hypercall::root_caller`), for a
/// VMCALL of any length, hv-spec's execution of the call with those holds
/// (`hv_spec::hypercall::interrupt::scan::spec::execution`), its per-VP steps and the root's
/// return, from `pre` to the return from `end`, from which other CPUs' runs reach the return from
/// `post`, the state as the components hold it after the call (`hv_spec::env::runs_settle`), as
/// T7 has it (`hv_spec::theorems::t7_hypercall_correctness`). `execution` needs that caller, which
/// the VP calls don't know of: `lemma_t7` supplies it, as it does for the other calls' `hypercall`.
/// The runs go from the call's end to `post`, as `handled` has them go to `post` for the other
/// calls: a VP that a triple fault shut down may gain events after its hold, which `post` shows.
/// The call is a simple one, as `execution` has it, which this states so that the dispatcher's
/// proofs needn't reveal `execution`. And it changes nothing that the partition table's lock guards
/// (`hv_spec::system::lock::guarded_alike`), which T7 doesn't say, and `lock::lemma_alike` needs.
pub open spec fn scan_ran(
    pre: State,
    end: State,
    post: State,
    cpu: CpuId,
    hc: Hypercall,
    outcome: Outcome,
    holds: Map<VpIndex, Hold>,
) -> bool {
    &&& hc is Simple
    &&& guarded_alike(pre, post)
    &&& root_caller(pre, cpu) ==> forall|len: nat|
        #![trigger returned(end, cpu, outcome, len)]
        {
            &&& execution(pre, returned(end, cpu, outcome, len), cpu, hc, outcome, len, holds)
            &&& env::runs_settle(
                returned(end, cpu, outcome, len),
                returned(post, cpu, outcome, len),
                cpu,
            )
        }
}

/// `ret` encodes `outcome` of the VMCALL with control word `rcx`: the result value in RAX once the
/// call completes, or the control word with the new rep start index in RCX if it continues
/// (`hv_spec::abi::vmcall_return`).
pub open spec fn encodes(ret: Return, rcx: u64, outcome: Outcome) -> bool {
    match ret {
        Return::Complete { rax } => outcome.status matches Some(st) && rax == abi::result_value(
            st,
            outcome.reps,
        ),
        Return::Continue { rcx: next } => outcome.status is None && next == abi::control_word(
            abi::code(rcx as nat),
            abi::fast(rcx as nat),
            abi::rep_count(rcx as nat),
            outcome.reps,
        ),
        _ => false,
    }
}

/// hv's output buffer `page` holds hv-spec's encoding of the outputs of hypercall `hc`, decoded
/// from inputs `i` in state `s`, which ran with `outcome`, where hv copies the buffer to the root's
/// output page (`abi::encode`): a successful simple call's output at the start, each completed
/// rep's withdrawn frame or translation at 8 times the rep's index, and what a malformed call's
/// failure writes at the start (GetVpState's required size, when its pages are too few).
pub open spec fn wrote(
    s: State,
    i: abi::decode::Inputs,
    hc: Hypercall,
    outcome: Outcome,
    page: Seq<u8>,
) -> bool {
    match hc {
        Hypercall::Simple { call } => outcome.status == Some(Status::Success) ==> {
            let bytes = output_page(s, i, call, outcome.out[0]);
            page.take(bytes.len() as int) =~= bytes
        },
        Hypercall::Rep { reps: _, start } => forall|k: int|
            0 <= k < outcome.out.len() && (outcome.out[k] is Frame || outcome.out[k] is Mapping)
                ==> page.subrange(8 * (start + k), 8 * (start + k) + 8) == rep_element(
                #[trigger] outcome.out[k],
            ),
        Hypercall::Malformed { start: _, code } => {
            let bytes = failure_output_page(s, i, code);
            page.take(bytes.len() as int) =~= bytes
        },
    }
}

/// The root's VMCALL with registers `regs` ran in state `s`, leaving `post`, with `page` as hv's
/// copy of its input page and `out_page` as its output buffer, and hv returns `ret`: with the
/// run-page and state-page bytes that the call's own component copied, if any, the call ran as
/// hv-spec decodes it in `s`, to a state `mid` that `post` is up to the pool moves of the
/// components, `out_page` holds its outputs as hv-spec encodes them, and `ret` encodes its outcome.
/// It's opaque, as `ran` is.
#[verifier::opaque]
pub open spec fn handled_in(
    s: State,
    post: State,
    regs: VmcallRegs,
    page: Seq<u8>,
    out_page: Seq<u8>,
    ret: Return,
) -> bool {
    exists|i: abi::decode::Inputs, outcome: Outcome, mid: State|
        {
            &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8 && i.page == page
            &&& #[trigger] ran(s, mid, abi::decode::decode(s, i), outcome)
            &&& pool_moves(mid, post)
            &&& wrote(s, i, abi::decode::decode(s, i), outcome, out_page)
            &&& encodes(ret, regs.rcx, outcome)
        }
}

/// The root's VMCALL with registers `regs`, a finalized child's AssertVirtualInterrupt (0303h),
/// ran from CPU `cpu` in state `s`, with its receivers' holds `holds`, to `end`, and the components
/// hold `post` after it, with `page` as hv's copy of its input page and `out_page` as its output
/// buffer, and hv returns `ret`: the call ran as hv-spec decodes it in `s`, as hv-spec's execution
/// of it with those holds (`scan_ran`), `out_page` holds its output as hv-spec encodes it, and
/// `ret` encodes its outcome. It's opaque, as `handled_in` is.
#[verifier::opaque]
pub open spec fn scan_handled_in(
    s: State,
    end: State,
    post: State,
    cpu: CpuId,
    regs: VmcallRegs,
    page: Seq<u8>,
    out_page: Seq<u8>,
    ret: Return,
    holds: Map<VpIndex, Hold>,
) -> bool {
    exists|i: abi::decode::Inputs, outcome: Outcome|
        {
            &&& i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8 && i.page == page
            &&& #[trigger] scan_ran(s, end, post, cpu, abi::decode::decode(s, i), outcome, holds)
            &&& wrote(s, i, abi::decode::decode(s, i), outcome, out_page)
            &&& encodes(ret, regs.rcx, outcome)
        }
}

/// The root's VMCALL from CPU `cpu` was handled from `pre`, the state as hv holds it under its
/// lock, to `post`, the state as hv holds it after, with its receivers' holds `holds`, which only a
/// finalized child's AssertVirtualInterrupt (0303h) has, and T7 takes
/// (`hv_spec::theorems::t7_hypercall_correctness`):
/// - with no holds, as `handled_in` says, in the state that the call found, to the state `after`
///   it, which is `post`, or from which other CPUs' runs reach `post`, as T7 has them
///   (`hv_spec::system::lock::runs_settle`). The calls that read no VP find `pre` itself, and leave
///   `post`; a VP call that finds its VP running fails in a state where it runs, and leaves `pre`,
///   which lags behind that state only in the VPs that other CPUs run
///   (`hv_spec::system::lock::runs_lag`);
/// - or as `scan_handled_in` says, in the state that the call found, with those holds, possibly
///   none: hv-spec's execution of the call, from whose end other CPUs' runs reach `post`. That form
///   says what the call did only if `cpu` runs the root at CPL 0
///   (`hv_spec::hypercall::root_caller`), as both its users require, `lemma_t7` and
///   `lock::lemma_alike` (`scan_ran`).
///
/// The state that the call found is `pre` with the VPs that other CPUs ran meanwhile as they were
/// then. It's opaque, as `ran` is.
#[verifier::opaque]
pub open spec fn handled(
    pre: State,
    post: State,
    cpu: CpuId,
    regs: VmcallRegs,
    page: Seq<u8>,
    out_page: Seq<u8>,
    ret: Return,
    holds: Map<VpIndex, Hold>,
) -> bool {
    ||| holds.dom().is_empty() && exists|lin: State, after: State|
        {
            &&& runs_settle(pre, lin, cpu)
            &&& #[trigger] handled_in(lin, after, regs, page, out_page, ret)
            &&& after == post || runs_settle(after, post, cpu)
        }
    ||| exists|lin: State, end: State|
        {
            &&& runs_settle(pre, lin, cpu)
            &&& #[trigger] scan_handled_in(lin, end, post, cpu, regs, page, out_page, ret, holds)
        }
}

/// The root's DispatchVp passes the generic checks with RDX `rdx` and R8 `r8`: the world switch
/// decodes and runs it from there.
pub open spec fn dispatch(pre: State, rcx: u64, rdx: u64, r8: u64) -> bool {
    &&& abi::code(rcx as nat) == hv_abi_verus::vp::call_code::DISPATCH_VP.0
    &&& forall|i: abi::decode::Inputs|
        i.rcx == rcx && i.rdx == rdx && i.r8 == r8 ==> #[trigger] abi::decode::generic_failure(
            pre,
            i,
        ) is None
}

/// hv's log of copies to the root's pages went from `before` to `after`: by one copy of bytes of
/// hv's output buffer `out_page`, at the same offset of frame `frame`, if `copies`, and by none
/// otherwise.
pub open spec fn copied_out(
    before: Seq<RootCopy>,
    after: Seq<RootCopy>,
    frame: u64,
    out_page: Seq<u8>,
    copies: bool,
) -> bool {
    if copies {
        let last = after.last();
        &&& after == before.push(last)
        &&& last.frame == frame
        &&& last.at + last.bytes.len() <= PAGE_SIZE
        &&& last.bytes == out_page.subrange(last.at as int, (last.at + last.bytes.len()) as int)
    } else {
        after == before
    }
}

/// The root's VMCALL with registers `regs` from CPL 0 isn't DispatchVp, passes the generic checks
/// in state `pre`, and passes its inputs in pages, so that hv copies its input page in.
pub open spec fn paged(pre: State, regs: VmcallRegs, page: Seq<u8>) -> bool {
    &&& (regs.ss_attributes >> 5u16) & 3 == 0
    &&& abi::code(regs.rcx as nat) != hv_abi_verus::vp::call_code::DISPATCH_VP.0
    &&& !abi::fast(regs.rcx as nat)
    &&& abi::decode::generic_failure(pre, inputs(regs, page)) is None
}

/// The root's VMCALL with registers `regs`, which passes its inputs in pages (`paged`) from `pre`
/// and leaves `post`, writes the output page that R8 names: it's a simple call that has an output
/// page, or a rep call that has one and whose header hv-spec takes, and the frame is still root
/// RAM in `post`.
pub open spec fn writes_out(pre: State, post: State, regs: VmcallRegs, page: Seq<u8>) -> bool {
    &&& paged(pre, regs, page)
    &&& match abi::decode::form(abi::code(regs.rcx as nat)) {
        Some(abi::decode::Form::Simple { output }) => output,
        Some(abi::decode::Form::Rep { output, .. }) => output && abi::decode::decode(
            pre,
            inputs(regs, page),
        ) is Rep,
        _ => false,
    }
    &&& abi::decode::root_ram(post, regs.r8 as nat / 4096)
}

/// The dispatcher's copies for the root's VMCALL with registers `regs`, which found the
/// components in `start`, refining `pre`, and left them in `end`, refining `post`, with `page` as
/// hv's copy of the input page and `out_page` as its output buffer: if the call passes its inputs
/// in pages (`paged`), `page` is what hv read of the frame that RDX names, in `start`
/// (`RootPages::read`); and hv's log of copies to the root's pages (`Model::copies`) grew by one
/// copy of `out_page`, to the frame that R8 names, if the call writes an output page there
/// (`writes_out`), and by none otherwise.
pub open spec fn copied<H: RootPages>(
    pre: State,
    post: State,
    regs: VmcallRegs,
    start: H,
    end: H,
    page: Seq<u8>,
    out_page: Seq<u8>,
) -> bool {
    &&& paged(pre, regs, page) ==> start.read(regs.rdx / PAGE_SIZE as u64, page)
    &&& copied_out(
        start.copies(),
        end.copies(),
        regs.r8 / PAGE_SIZE as u64,
        out_page,
        writes_out(pre, post, regs, page),
    )
}

/// The root exit loop's registers once it applies `ret` to the VMCALL of `len` bytes: RAX and RIP
/// past the VMCALL for a completed call, RCX alone for a continued one.
pub open spec fn applied(regs: Regs, ret: Return, len: nat) -> Regs {
    match ret {
        Return::Complete { rax } => abi::past_vmcall(regs, len).insert(
            abi::reg(register_name::RAX),
            rax as int,
        ),
        Return::Continue { rcx } => regs.insert(abi::reg(register_name::RCX), rcx as int),
        _ => regs,
    }
}

/// State `s` with the CPUs' real caches `reads` in place of the ones that it models: T4 for hv's
/// CPUs is hv-spec's T4 (`t4_tlb_safety`) of this state.
pub open spec fn with_caches(s: State, reads: spec_fn(CpuId) -> Set<TlbEntry>) -> State {
    State { cpus: Map::new(s.cpus.dom(), |c: CpuId| Cpu { tlb: reads(c), ..s.cpus[c] }), ..s }
}

/// `d` is what the control word's decoding gives for `regs`, and the VMCALL passes all the
/// generic checks, its frames' included.
pub open spec fn checked(pre: State, regs: VmcallRegs, d: Decoded) -> bool {
    let rcx = regs.rcx as nat;
    &&& abi::control_wf(rcx)
    &&& abi::decode::form(abi::code(rcx)) == Some(d.form@)
    &&& d.code as nat == abi::code(rcx)
    &&& d.count as nat == abi::rep_count(rcx)
    &&& d.start as nat == abi::rep_start(rcx)
    &&& d.count <= hv_abi_verus::hypercall::control::MAX_REPS
    &&& !(d.form is Rep) ==> d.count == 0 && d.start == 0
    &&& d.form matches Form::Rep { max, .. } ==> d.start < d.count <= max
    &&& forall|i: abi::decode::Inputs|
        i.rcx == regs.rcx && i.rdx == regs.rdx && i.r8 == regs.r8
            ==> #[trigger] abi::decode::generic_failure(pre, i) is None
}

/// The state in hv-spec's model after simple or malformed call `hc` returned `s` with output
/// `out`: the call's effect if it succeeded, and `pre` otherwise. It's opaque, as `ran` is.
#[verifier::opaque]
pub open spec fn simple_mid(
    pre: State,
    hc: Hypercall,
    s: hv_abi_verus::hypercall::Status,
    out: Output,
) -> State {
    if hc is Simple && s.0 == hv_abi_verus::hypercall::status::SUCCESS.0 {
        effect(pre, 0, hc->call, out, 0)
    } else {
        pre
    }
}

/// The outcome of a simple call that returned `s` and, on success, output `out`.
pub open spec fn simple_outcome(s: hv_abi_verus::hypercall::Status, out: Output) -> Outcome {
    Outcome {
        status: Some(crate::result::spec::status(s)),
        reps: 0,
        out: if s.0 == hv_abi_verus::hypercall::status::SUCCESS.0 {
            seq![out]
        } else {
            seq![]
        },
    }
}

/// What the decoding of the VMCALL with registers `regs` and input page `page` reads, with no
/// other page and no guest memory: the calls that the dispatcher decodes itself read neither.
pub open spec fn inputs(regs: VmcallRegs, page: Seq<u8>) -> abi::decode::Inputs {
    abi::decode::Inputs {
        rcx: regs.rcx as nat,
        rdx: regs.rdx as nat,
        r8: regs.r8 as nat,
        page,
        state: Seq::empty(),
        control: Seq::empty(),
        registers: Seq::empty(),
        guest: Map::empty(),
        tsc: 0,
    }
}

/// The outcome of a call that fails with `s` after `reps` reps, before doing anything.
pub open spec fn failed(s: hv_abi_verus::hypercall::Status, reps: u16) -> Outcome {
    Outcome { status: Some(crate::result::spec::status(s)), reps: reps as nat, out: seq![] }
}

/// The outcome of a rep call's execution that completed `end` reps with outputs `outs`, and
/// ended with `status`, or continues if `None`.
pub open spec fn rep_outcome(
    end: u16,
    status: Option<hv_abi_verus::hypercall::Status>,
    outs: Seq<Output>,
) -> Outcome {
    Outcome {
        status: match status {
            Some(s) => Some(crate::result::spec::status(s)),
            None => None,
        },
        reps: end as nat,
        out: outs,
    }
}

} // verus!
