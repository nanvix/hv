// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! One execution of the root's VMCALL (docs/abi.md, "Calling convention"): the privilege check,
//! the decoding, the call, and how hv returns to the root.
//!
//! The root exit loop hands the dispatcher the root's VMCALL registers and applies the [`Return`].
//! The dispatcher checks the control word and the pages, copies the input page once into hv's
//! buffer, and decodes and acts only on that copy; it writes the output once, at the end.

use vstd::prelude::*;

use hv_abi_verus::hypercall::{PAGE_SIZE, Status, status};
use hv_abi_verus::vp::call_code::DISPATCH_VP;
#[cfg(verus_only)]
use hv_spec::abi::decode::{Inputs, decode, generic_failure, root_ram};
#[cfg(verus_only)]
use hv_spec::hypercall::Outcome;
#[cfg(verus_only)]
use hv_spec::invariant::inv;
use hv_spec::state::State;

use crate::call;
use crate::control::{self, Decoded, Form};
#[cfg(verus_only)]
use crate::handler::spec::model;
use crate::handler::{DiagCalls, Holds, MemoryCalls, PartitionCalls, RootPages, VpCalls};
use crate::page::Page;
use crate::rep::{self, Clock, RepCall};
use crate::result;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The root's registers that its VMCALL passes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VmcallRegs {
    pub rcx: u64,
    pub rdx: u64,
    pub r8: u64,
    /// SS's attributes, as VMX's access rights and the TLFS's segment attributes lay them out:
    /// the DPL, which is the CPL, is in bits 6:5.
    pub ss_attributes: u16,
}

/// How hv returns to the root from its VMCALL.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Return {
    /// Injects #UD, with RIP still at the VMCALL: the root's user mode called hv.
    Ud,
    /// The call completed: RAX gets `rax`, RDX and R8 a fast call's outputs, and RIP moves past
    /// the VMCALL.
    Complete { rax: u64, fast_out: Option<(u64, u64)> },
    /// The rep call continues: RCX gets the control word with the new rep start index, and RIP
    /// stays at the VMCALL.
    Continue { rcx: u64 },
    /// DispatchVp, which the world switch runs and completes.
    DispatchVp { partition: u64, vp: u64 },
}

/// Runs the root's VMCALL from the CPU with index `cpu`, which is hv-spec's CPU `cpu`, with
/// registers `regs`, with `input` and `output` as hv's copies of the input and output pages, and
/// returns how hv returns to the root, the state after the call, and its receivers' holds, which
/// only a finalized child's AssertVirtualInterrupt (0303h) has (`spec::handled`).
pub fn handle<H, C: Clock>(
    h: &mut H,
    clock: &mut C,
    pre: Ghost<State>,
    cpu: u32,
    regs: VmcallRegs,
    input: &mut Page,
    output: &mut Page,
) -> (r: (Return, Ghost<State>, Ghost<Holds>)) where
    H: PartitionCalls + MemoryCalls + VpCalls + DiagCalls + RootPages,

    requires
        old(h).refines(pre@),
        inv(pre@),
        pre@.cpus.contains_key(cpu as nat),
    ensures
        final(h).refines(r.1@),
        final(h).kept(old(h)),
        r.0 is Ud == ((regs.ss_attributes >> 5u16) & 3 != 0),
        r.0 is Ud || r.0 is DispatchVp ==> r.1@ == pre@,
        r.0 matches Return::DispatchVp { partition, vp } ==> spec::dispatch(
            pre@,
            regs.rcx,
            regs.rdx,
            regs.r8,
        ) && partition == regs.rdx && vp == regs.r8,
        r.0 is Complete || r.0 is Continue ==> spec::handled(
            pre@,
            r.1@,
            cpu as nat,
            regs,
            final(input)@,
            final(output)@,
            r.0,
            model(r.2@),
        ),
        r.0 is Continue ==> final(clock).passed(),
        spec::copied(pre@, r.1@, regs, *old(h), *final(h), final(input)@, final(output)@),
{
    proof {
        h.lemma_kept_refl();
    }
    if (regs.ss_attributes >> 5u16) & 3 != 0 {
        return (Return::Ud, pre, Ghost(Map::empty()));
    }
    let d = match control::decode(regs.rcx, regs.rdx, regs.r8) {
        Ok(d) => d,
        Err(m) => {
            let ret = complete(m.status, m.reps);
            proof {
                proofs::lemma_rejected(
                    pre@,
                    cpu as nat,
                    regs,
                    input@,
                    output@,
                    m.status,
                    m.reps,
                    ret,
                );
            }
            return (ret, pre, Ghost(Map::empty()));
        },
    };
    if d.code == DISPATCH_VP.0 {
        proof {
            proofs::lemma_dispatch_form();
        }
        return (Return::DispatchVp { partition: regs.rdx, vp: regs.r8 }, pre, Ghost(Map::empty()));
    }
    match d.form {
        Form::Fast => {},
        Form::Simple { output: has_output } | Form::Rep { output: has_output, .. } => {
            let out = regs.r8 / PAGE_SIZE as u64;
            if !h.copy_in(pre, regs.rdx / PAGE_SIZE as u64, input) || has_output && !h.root_ram(
                pre,
                out,
            ) {
                let ret = complete(status::ACCESS_DENIED, d.start);
                proof {
                    let i = spec::inputs(regs, input@);
                    assert(generic_failure(pre@, i) == Some(status::ACCESS_DENIED));
                    proofs::lemma_rejected(
                        pre@,
                        cpu as nat,
                        regs,
                        input@,
                        output@,
                        status::ACCESS_DENIED,
                        d.start,
                        ret,
                    );
                }
                return (ret, pre, Ghost(Map::empty()));
            }
        },
    }
    match d.form {
        Form::Rep { .. } => {
            let (ret, post) = run_reps(h, clock, pre, regs, d, input, output);
            proof {
                proofs::lemma_still(pre@, post@, cpu as nat, regs, input@, output@, ret);
            }
            (ret, post, Ghost(Map::empty()))
        },
        _ => simple(h, pre, cpu, regs, d, input, output),
    }
}

/// Runs the simple or fast call that `d` decodes from `regs`, but DispatchVp, from CPU `cpu`, with
/// hv's copy of the input page `input`, and writes its output to `output` and, if the call has an
/// output page, to the root's output page. Returns how hv returns to the root, the state after the
/// call, and its receivers' holds, which only a finalized child's AssertVirtualInterrupt (0303h)
/// has. It hands the VP calls to `vp`.
#[verifier::spinoff_prover]
fn simple<H: PartitionCalls + VpCalls + DiagCalls + RootPages>(
    h: &mut H,
    pre: Ghost<State>,
    cpu: u32,
    regs: VmcallRegs,
    d: Decoded,
    input: &Page,
    output: &mut Page,
) -> (r: (Return, Ghost<State>, Ghost<Holds>))
    requires
        old(h).refines(pre@),
        inv(pre@),
        pre@.cpus.contains_key(cpu as nat),
        spec::checked(pre@, regs, d),
        !(d.form is Rep),
        d.code != DISPATCH_VP.0,
    ensures
        final(h).refines(r.1@),
        final(h).kept(old(h)),
        r.0 is Complete,
        spec::handled(pre@, r.1@, cpu as nat, regs, input@, final(output)@, r.0, model(r.2@)),
        spec::copied_out(
            old(h).copies(),
            final(h).copies(),
            regs.r8 / PAGE_SIZE as u64,
            final(output)@,
            d.form == (Form::Simple { output: true }) && root_ram(r.1@, regs.r8 as nat / 4096),
        ),
{
    let class = d.code >> 8u16;
    if class != 0 && class != 5 {
        return vp(h, pre, cpu, regs, d, input, output);
    }
    let ghost i = spec::inputs(regs, input@);
    let ghost start = *h;
    proof {
        proofs::lemma_class(pre@, i);
        proofs::lemma_shift8(d.code);
        h.lemma_kept_refl();
    }
    let (s, length, post, Ghost(out)) = if class == 0 {
        call::partition::run(h, pre, regs.rcx, regs.rdx, input, output)
    } else {
        let (s, length, out) = call::diag::run(h, pre, regs.rcx, input, output);
        (s, length, pre, out)
    };
    if let Form::Simple { output: true } = d.form {
        let ghost called = *h;
        h.copy_out(post, regs.r8 / PAGE_SIZE as u64, output, 0, length);
        proof {
            h.lemma_kept_trans(&called, &start);
        }
    }
    let ret = complete(s, 0);
    proof {
        let hc = decode(pre@, i);
        assert(crate::call::spec::simple_ran(pre@, post@, hc, s, out));
        assert(crate::call::spec::simple_wrote(pre@, i, hc, s, out, output@, length as nat));
        proofs::lemma_simple(pre@, post@, i, hc, s, out, output@, length as nat);
        let (mid, outcome) = (spec::simple_mid(pre@, hc, s, out), spec::simple_outcome(s, out));
        proofs::lemma_handled(pre@, mid, post@, regs, i, outcome, output@, ret);
        proofs::lemma_still(pre@, post@, cpu as nat, regs, input@, output@, ret);
    }
    (ret, post, Ghost(Map::empty()))
}

/// Runs the VP call (classes 2 to 4) that `d` decodes from `regs`, from CPU `cpu`, with hv's copy of
/// the input page `input`, as `simple` runs the others: the components run it and write its output
/// to `output`, which hv copies to the root's output page if the call has one. Returns how hv
/// returns to the root, the state after the call, and its receivers' holds, which only a finalized
/// child's AssertVirtualInterrupt (0303h) has.
fn vp<H: VpCalls + RootPages>(
    h: &mut H,
    pre: Ghost<State>,
    cpu: u32,
    regs: VmcallRegs,
    d: Decoded,
    input: &Page,
    output: &mut Page,
) -> (r: (Return, Ghost<State>, Ghost<Holds>))
    requires
        old(h).refines(pre@),
        inv(pre@),
        pre@.cpus.contains_key(cpu as nat),
        spec::checked(pre@, regs, d),
        !(d.form is Rep),
        d.code != DISPATCH_VP.0,
        d.code >> 8u16 != 0,
        d.code >> 8u16 != 5,
    ensures
        final(h).refines(r.1@),
        final(h).kept(old(h)),
        r.0 is Complete,
        spec::handled(pre@, r.1@, cpu as nat, regs, input@, final(output)@, r.0, model(r.2@)),
        spec::copied_out(
            old(h).copies(),
            final(h).copies(),
            regs.r8 / PAGE_SIZE as u64,
            final(output)@,
            d.form == (Form::Simple { output: true }) && root_ram(r.1@, regs.r8 as nat / 4096),
        ),
{
    let ghost start = *h;
    proof {
        proofs::lemma_class(pre@, spec::inputs(regs, input@));
        proofs::lemma_shift8(d.code);
        h.lemma_kept_refl();
    }
    let r = h.vp_call(pre, cpu, regs, input, output);
    if let Form::Simple { output: true } = d.form {
        let ghost called = *h;
        h.copy_out(r.2, regs.r8 / PAGE_SIZE as u64, output, 0, r.1);
        proof {
            h.lemma_kept_trans(&called, &start);
        }
    }
    let ret = complete(r.0, 0);
    proof {
        proofs::lemma_vp_handled(pre@, cpu as nat, regs, input@, output@, r, ret);
    }
    (ret, r.2, r.6)
}

/// Runs the rep call that `d` decodes from `regs`, from its rep start index, with hv's copy of the
/// input page `input`, and writes the output elements of the reps it completes to `output` and
/// to the root's output page. Returns how hv returns to the root, and the state after the reps.
fn run_reps<H: MemoryCalls + RootPages, C: Clock>(
    h: &mut H,
    clock: &mut C,
    pre: Ghost<State>,
    regs: VmcallRegs,
    d: Decoded,
    input: &Page,
    output: &mut Page,
) -> (r: (Return, Ghost<State>))
    requires
        old(h).refines(pre@),
        inv(pre@),
        spec::checked(pre@, regs, d),
        d.form is Rep,
    ensures
        final(h).refines(r.1@),
        final(h).kept(old(h)),
        r.0 is Complete || r.0 is Continue,
        spec::handled_in(pre@, r.1@, regs, input@, final(output)@, r.0),
        r.0 is Continue ==> final(clock).passed(),
        spec::copied_out(
            old(h).copies(),
            final(h).copies(),
            regs.r8 / PAGE_SIZE as u64,
            final(output)@,
            d.form matches Form::Rep { output: true, .. } && decode(
                pre@,
                spec::inputs(regs, input@),
            ) is Rep && root_ram(r.1@, regs.r8 as nat / 4096),
        ),
{
    let ghost i = spec::inputs(regs, input@);
    let ghost start = *h;
    proof {
        proofs::lemma_class(pre@, i);
        h.lemma_kept_refl();
    }
    let reps = match call::memory::reps(regs.rcx, d.count, input) {
        Some(reps) => reps,
        None => {
            let ret = complete(status::INVALID_PARAMETER, d.start);
            proof {
                proofs::lemma_invalid_header(pre@, i, d.start);
                let outcome = spec::failed(status::INVALID_PARAMETER, d.start);
                proofs::lemma_handled(pre@, pre@, pre@, regs, i, outcome, output@, ret);
            }
            return (ret, pre);
        },
    };
    proof {
        assert(hv_spec::abi::decode::memory::decode(i) is Rep);
    }
    let call = RepCall { reps, count: d.count, start: d.start };
    let ghost before = output@;
    let (end, status, post, Ghost(outs), _) = rep::run(h, clock, pre, call, input, output);
    if reps.has_output() {
        let (at, length) = (8 * d.start as usize, 8 * (end - d.start) as usize);
        let ghost ran = *h;
        h.copy_out(post, regs.r8 / PAGE_SIZE as u64, output, at, length);
        proof {
            h.lemma_kept_trans(&ran, &start);
        }
    }
    let ret = match status {
        Some(s) => complete(s, end),
        None => Return::Continue { rcx: control::with_start(regs.rcx, end) },
    };
    proof {
        proofs::lemma_reps(
            pre@,
            post@,
            decode(pre@, i),
            call,
            input@,
            (before, output@),
            end,
            status,
            outs,
        );
        let mid = rep::spec::reached(pre@, call, input@, outs, end as nat);
        let outcome = spec::rep_outcome(end, status, outs);
        proofs::lemma_handled(pre@, mid, post@, regs, i, outcome, output@, ret);
    }
    (ret, post)
}

/// The result of a call that completes with `status` after `reps` reps.
fn complete(status: Status, reps: u16) -> (ret: Return)
    requires
        reps <= hv_abi_verus::hypercall::control::MAX_REPS,
    ensures
        ret == (Return::Complete { rax: ret->rax, fast_out: None }),
        ret->rax as nat == hv_spec::abi::result_value(result::spec::status(status), reps as nat),
{
    Return::Complete { rax: result::value(status, reps), fast_out: None }
}

} // verus!
