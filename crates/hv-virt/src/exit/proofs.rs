// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::exit as model;
use hv_spec::exit::ExitInfo as ModelInfo;
use hv_spec::exit::proofs::lemma_page_not_kept;
use hv_spec::hypercall::fast_path::page_msrs;
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::State;

use crate::guest::spec::Guest;
use crate::nested::spec::perms;

use super::spec::*;
use super::*;

verus! {

/// hv's routing agrees with hv-spec's exits (`agrees`), whatever the hardware reported about the
/// exit (`info`), given four facts that the refinement provides: the partition's MSR policy
/// decides `covered`, a child's nested fault is an access that its address space doesn't allow,
/// a child's MSR policy holds none of the hypercall page's MSRs, and `vlapic` is a child's
/// partition's stage B flag (`apic`), with `halt` what hv decides at a stage B child's HLT, which
/// is hv-spec's decision for the VP that the HLT leaves (`halt_decision` of `hlt_vp`), and None
/// elsewhere. The third holds until hv keeps children's hypercall pages (docs/abi.md,
/// "Enlightenment fast paths"; world-switch's to implement): hv-partition's policies lie within
/// the handleable MSRs (`fast_path::proofs::lemma_msr_policy_plain`).
pub proof fn lemma_route(
    s: State,
    cpu: CpuId,
    e: Exit,
    g: Guest,
    covered: bool,
    vmm_window: bool,
    vlapic: bool,
    insn: Seq<u8>,
    halt: Option<model::Halt>,
    info: ModelInfo,
)
    requires
        s.cpus.contains_key(cpu),
        e matches Exit::Msr { msr, .. } ==> covered == s.partitions[s.running(
            cpu,
        ).partition].policy.msrs.contains(msr as nat),
        e matches Exit::NestedFault { gpa, access, .. } ==> s.running(cpu).partition == ROOT || !(
        s.aspace(s.running(cpu).partition).contains_key((gpa / 4096) as nat) && perms(
            access,
        ).within(s.aspace(s.running(cpu).partition)[(gpa / 4096) as nat].perms)),
        s.running(cpu).partition != ROOT ==> page_msrs().disjoint(
            s.partitions[s.running(cpu).partition].policy.msrs,
        ),
        s.running(cpu).partition != ROOT ==> vlapic == s.partitions[s.running(cpu).partition].apic,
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
                route(e, root, covered, vmm_window, vlapic),
                model_exit(e, g, root, covered, vmm_window, insn, halt),
                info,
            )
        }),
{
    if s.running(cpu).partition != ROOT {
        lemma_page_not_kept(s.partitions[s.running(cpu).partition]);
    }
}

/// hv's return of a child's CPU to the root right after it handled an exit is hv-spec's
/// `Exit::Yield` step, from the state that handling the exit left (`after_handled`), whatever exit
/// that was, but a stage B HLT that ended the run itself (Window or Sleep), after which there's no
/// run to yield. So it covers both of the owner's rules against exception-delivery loops: the
/// return after an exception that interrupted a delivery (`reflect::reflection`'s `to_root`), and
/// the return after `HANDLED_LIMIT` handled exits.
pub proof fn lemma_yield(s: State, cpu: CpuId, x: Option<model::Exit>, info: ModelInfo)
    requires
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        x matches Some(model::Exit::StageBHlt { decision }) ==> decision is Wake,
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

} // verus!
