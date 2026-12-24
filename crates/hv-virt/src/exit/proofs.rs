// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::exit as model;
use hv_spec::exit::ExitInfo as ModelInfo;
use hv_spec::hypercall::child_code;
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::State;

use crate::guest::spec::Guest;
use crate::nested::spec::perms;

use super::spec::*;
use super::*;

verus! {

/// hv's routing agrees with hv-spec's exits (`agrees`), whatever the hardware reported about the
/// exit (`info`), given the facts that the refinement provides: the policy and the vLAPIC
/// decide `covered` (`model::covers`); a child's nested fault is an access its space doesn't allow,
/// or one at an address that the processor refuses (`reserved`);
/// hv refuses a child's VMCALL itself (`refused`) exactly when it keeps the partition's hypercall
/// page and the TLFS refuses the call (`model::refused`); a child's VMCALL isn't in its
/// partition's hypercall policy while hv keeps the page (one that it lists is hv's to serve,
/// hv-spec's `Exit::FastCall`, which hv-vp's run handles apart, `child::fast`); and
/// `vlapic` is a child's partition's stage B flag (`apic`), with `halt` what hv decides at a
/// stage B child's HLT, which is hv-spec's decision for the VP that the HLT leaves
/// (`halt_decision` of `hlt_vp`), and None elsewhere. The root has no vLAPIC (`inv_root`), and a
/// stage B access carries the result that the VP's vLAPIC allows. A child's access to the hypercall
/// page's MSRs that its policy covers is hv's (`served`), whether or not hv keeps the page, and so
/// is its access to the VP index's or reference time's MSRs, at any host TSC `tsc`, and the root's
/// intercepts carry whatever the CPU answered (`observed`).
pub proof fn lemma_route(
    s: State,
    cpu: CpuId,
    e: Exit,
    g: Guest,
    covered: bool,
    vmm_window: bool,
    vlapic: bool,
    insn: Seq<u8>,
    refused: bool,
    halt: Option<model::Halt>,
    result: model::ApicResult,
    tsc: nat,
    observed: model::Observed,
    info: ModelInfo,
)
    requires
        s.cpus.contains_key(cpu),
        !s.partitions[ROOT].apic,
        e matches Exit::Msr { msr, .. } ==> covered == model::covers(
            s.partitions[s.running(cpu).partition],
            msr as nat,
        ),
        e matches Exit::NestedFault { gpa, access, reserved, .. } ==> s.running(cpu).partition
            == ROOT || reserved || !(s.aspace(s.running(cpu).partition).contains_key(
            (gpa / 4096) as nat,
        ) && perms(access).within(s.aspace(s.running(cpu).partition)[(gpa / 4096) as nat].perms)),
        e is Hypercall && s.running(cpu).partition != ROOT ==> {
            let part = s.partitions[s.running(cpu).partition];
            let regs = s.vp(s.running(cpu)).regs;
            &&& refused == (model::keeps_page(part) && model::refused(regs, part.hypercall_page))
            &&& model::keeps_page(part) ==> !part.hypercall_policy.contains(child_code(regs))
        },
        s.running(cpu).partition != ROOT ==> vlapic == s.partitions[s.running(cpu).partition].apic,
        s.running(cpu).partition != ROOT && vlapic ==> (apic_access(e) matches Some(op)
            ==> model::vp_apic_allows(s.vp(s.running(cpu)), op, result, info, tsc)),
        e is Hlt && s.running(cpu).partition != ROOT && vlapic ==> halt == Some(
            model::halt_decision(model::hlt_vp(s, cpu, info)),
        ),
        !(e is Hlt && s.running(cpu).partition != ROOT && vlapic) ==> halt is None,
    ensures
        ({
            let root = s.running(cpu).partition == ROOT;
            agrees(
                s,
                cpu,
                route(e, root, covered, vmm_window, refused, vlapic),
                model_exit(
                    e,
                    g,
                    root,
                    covered,
                    vmm_window,
                    vlapic,
                    insn,
                    refused,
                    halt,
                    result,
                    tsc,
                    observed,
                ),
                info,
            )
        }),
{
}

/// hv's return of a child's CPU to the root right after it handled an exit is hv-spec's
/// `Exit::Yield` step, from the state that handling the exit left (`after_handled`), whatever exit
/// that was, but a stage B HLT or an EOI broadcast that ended the run itself, after which there's no
/// run to yield. So it covers both of the owner's rules against exception-delivery loops: the
/// return after an exception that interrupted a delivery (`reflect::reflection`'s `to_root`), and
/// the return after `HANDLED_LIMIT` handled exits.
pub proof fn lemma_yield(s: State, cpu: CpuId, x: Option<model::Exit>, info: ModelInfo)
    requires
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        x matches Some(model::Exit::StageBHlt { decision }) ==> decision is Wake,
        x matches Some(model::Exit::Apic { result, .. }) ==> !model::eoi_broadcast(result),
    ensures
        model::exit(
            after_handled(s, cpu, x, info),
            yielded(s, cpu, x, info),
            cpu,
            model::Exit::Yield,
            info,
        ),
{
}

/// A `reportable` exit's own report of it (`ExitInfo::report`) reports it (`ExitInfo::reports`):
/// hv-spec decodes its IDT-vectoring information as the delivery that the exit cut short
/// (`event::proofs::lemma_vectored`, `event::proofs::lemma_encoded`), with the exit's instruction
/// length, which is a software event's own as far as its pending interruption holds it.
pub proof fn lemma_report(info: ExitInfo)
    requires
        info.reportable(),
    ensures
        info.reports(info.report()),
{
    use crate::event::spec::{encoded, interruption};
    let (m, len) = (info.report(), info.insn_len);
    let (vectoring, code) = encoded(info.interrupted);
    crate::event::proofs::lemma_vectored(m, vectoring, code, len);
    crate::event::proofs::lemma_encoded(info.interrupted, len);
    if let Some(Injection::Software { insn_len, .. }) = info.interrupted {
        assert(len & 0xf == insn_len & 0xf) by (bit_vector)
            requires
                len == insn_len & 0xf,
        ;
    }
    assert(model::cut_short(m) == interruption(info.interrupted) as int);
}

} // verus!
