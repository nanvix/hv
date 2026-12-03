// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::exit as model;
use hv_spec::exit::ExitInfo as ModelInfo;
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::State;

use crate::guest::spec::Guest;

use super::spec::*;
use super::*;

verus! {

/// hv's routing agrees with hv-spec's exits (`agrees`), whatever the hardware reported about the
/// exit (`info`), given two facts that the refinement provides: the partition's MSR policy decides
/// `covered`, and a child's nested fault is an access that its address space doesn't allow.
pub proof fn lemma_route(
    s: State,
    cpu: CpuId,
    e: Exit,
    g: Guest,
    covered: bool,
    vmm_window: bool,
    insn: Seq<u8>,
    info: ModelInfo,
)
    requires
        s.cpus.contains_key(cpu),
        e matches Exit::Msr { msr, .. } ==> covered == s.partitions[s.running(
            cpu,
        ).partition].policy.msrs.contains(msr as nat),
        e matches Exit::NestedFault { gpa, access, .. } ==> s.running(cpu).partition == ROOT || !(
        s.aspace(s.running(cpu).partition).contains_key((gpa / 4096) as nat) && access@.within(
            s.aspace(s.running(cpu).partition)[(gpa / 4096) as nat].perms,
        )),
    ensures
        ({
            let root = s.running(cpu).partition == ROOT;
            agrees(
                s,
                cpu,
                route(e, root, covered, vmm_window),
                model_exit(e, g, root, covered, vmm_window, insn),
                info,
            )
        }),
{
}

/// hv's return of a child's CPU to the root right after it handled an exit is hv-spec's
/// `Exit::Yield` step, from the state that handling the exit left (`after_handled`), whatever exit
/// that was. So it covers both of the owner's rules against exception-delivery loops: the return
/// after an exception that interrupted a delivery (`reflect::reflection`'s `to_root`), and the
/// return after `HANDLED_LIMIT` handled exits.
pub proof fn lemma_yield(s: State, cpu: CpuId, x: Option<model::Exit>, info: ModelInfo)
    requires
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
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
