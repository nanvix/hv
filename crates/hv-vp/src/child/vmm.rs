// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why no exit that hv handles itself goes to the VMM (`Handled::Vmm`), for the proofs (T7): a
//! child exits only as its block lets it (hv-virt's `Guest::allows_exit`, `cr_exit_ok`), and every
//! child's block has the children's filter and hv's exact ownership of CR0's and CR4's bits
//! (`record::spec::child_exits`). So the MSRs whose accesses reach the host are IA32_XSS and
//! IA32_PRED_CMD, which it handles itself (`spec::host_handles`), and the control-register accesses
//! that exit are those that the run handles (`spec::cr_access`).

use vstd::prelude::*;

use hv_abi_verus::policy::HANDLEABLE_MSRS;
use hv_virt::exit::{CrOp, Disposition, Exit, spec_route};
use hv_virt::filter::FilterPolicy;
use hv_virt::guest::Fixed;
use hv_virt::guest::spec::Guest;

use super::mtrr::spec::answered;
use super::spec::{cr_access, handleable, host_handles, source, synthetic_msr};
use super::{handles, hands_window, routed};
use crate::exits::{IA32_DEBUGCTL, OWNED_CR0, OWNED_CR4};
use crate::record::spec::child_exits;
use crate::switch::proofs::lemma_policy_exits;
use crate::switch::spec::apic_msr;
use crate::switch::{ChildFilter, IA32_SPEC_CTRL, children_filter};

verus! {

/// A child's RDMSR or WRMSR of `msr` that exits, in guest `g`, whose MSR the policy can hold
/// (`handleable`), and that the run handles neither itself (`child::msr_exit`: a write to
/// IA32_DEBUGCTL, IA32_SPEC_CTRL, the synthetic MSRs, and fast path 5's) is one that the host
/// handles itself: by the children's filter, an access to IA32_XSS or IA32_PRED_CMD
/// (`switch::proofs::lemma_policy_exits`).
pub proof fn lemma_msr_host(g: Guest, msr: u32, write: bool)
    requires
        child_exits(g),
        g.allows_exit(Exit::Msr { msr, write }),
        handleable(msr),
        !(write && msr == IA32_DEBUGCTL),
        msr != IA32_SPEC_CTRL,
        !synthetic_msr(msr),
        !answered(msr),
    ensures
        host_handles(Exit::Msr { msr, write }),
{
    reveal(children_filter);
    let i = choose|i: int| 0 <= i < HANDLEABLE_MSRS@.len() && HANDLEABLE_MSRS@[i] == msr;
    let f = if g.filter == (ChildFilter { spec_ctrl: true }).view() {
        ChildFilter { spec_ctrl: true }
    } else {
        ChildFilter { spec_ctrl: false }
    };
    assert(!f.native(msr, write));
    lemma_policy_exits(f, i);
}

/// A child's access `op` to control register `cr` that exits, in guest `g`, is one that the run
/// handles (`spec::cr_access`): with hv's exact ownership of CR0's bits, LMSW and CLTS never exit,
/// a read exits only from CR8, and with CR4's shadow 0, a MOV to CR4 exits only where it sets a bit
/// that hv owns.
pub proof fn lemma_cr_host(g: Guest, cr8: u8, cr: u8, op: CrOp, len: u8, fixed: Fixed)
    requires
        child_exits(g),
        g.allows_exit(Exit::CrAccess { cr, op }),
        g.cr_exit_ok(Exit::CrAccess { cr, op }),
    ensures
        !(cr_access(g, cr8, cr, op, len, fixed).2 is Vmm),
{
    assert(OWNED_CR0 == 0xe000_0020) by (compute_only);
    let shadow = g.cr0_owned.shadow;
    match op {
        CrOp::Write { gpr } => {
            let v = source(g, gpr);
            assert(v == g.cr_operand(gpr));
            assert((v ^ 0) & OWNED_CR4 == v & OWNED_CR4) by (bit_vector);
        },
        CrOp::Lmsw { source } => {
            let s = source as u64;
            assert((s ^ shadow) & 0xe000_0020u64 & 0xe == 0) by (bit_vector);
            assert(0xe000_0020u64 & 1 == 0) by (bit_vector);
        },
        CrOp::Clts => {
            assert(0xe000_0020u64 & 8 == 0) by (bit_vector);
        },
        CrOp::Read { .. } => {},
    }
}

/// Exit `e` of a child's VP with guest `g`, whose record says whether it's a stage B VP's (`apic`),
/// that its block lets it make, is one that `route` has hv handle only where hv handles it
/// (`child::handles`), if a covered MSR is the vLAPIC's or one that a policy can hold, and the
/// vLAPIC's are covered (`child::covers`). And its disposition is `route`'s (`child::routed`), which
/// hands the VMM the exit of a window that's the VMM's, and no other window's (`child::hands_window`).
pub proof fn lemma_handles(
    g: Guest,
    apic: bool,
    e: Exit,
    covered: bool,
    vmm_window: bool,
    refused: bool,
)
    requires
        g.allows_exit(e),
        g.cr_exit_ok(e),
        covered ==> (e matches Exit::Msr { msr, .. } ==> (apic && apic_msr(msr)) || handleable(
            msr,
        )),
        apic && (e matches Exit::Msr { msr, .. } && apic_msr(msr)) ==> covered,
    ensures
        handles(g, apic, spec_route(e, false, covered, vmm_window, refused, apic), e),
        routed(apic, spec_route(e, false, covered, vmm_window, refused, apic), e),
        hands_window(spec_route(e, false, covered, vmm_window, refused, apic), e, vmm_window),
{
    reveal(handles);
    reveal(routed);
}

/// An exit that `d` has hv handle (`child::handles`), and that is none of an MSR access, a
/// VMCALL, a control-register access, CPUID, an exception, and a stage B VP's HLT, is one that
/// hv handles itself (`child::handle_exit`'s hand-off to `vmm_exit`, `own::handle`).
pub proof fn lemma_host_handles(g: Guest, apic: bool, d: Disposition, e: Exit)
    requires
        handles(g, apic, d, e),
        d is Handle,
        !(e is Msr),
        !(e is Hypercall),
        !(e is CrAccess),
        !(e is Cpuid),
        !(e is Exception),
        !(apic && e is Hlt),
    ensures
        host_handles(e),
{
    reveal(handles);
}

} // verus!
