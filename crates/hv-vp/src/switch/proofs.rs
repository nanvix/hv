// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::policy::HANDLEABLE_MSRS;
use hv_hwspec::regs::*;
use hv_hwspec::vmx::controls::VmcsControls;

use super::spec::*;
use super::{ChildFilter, IA32_SPEC_CTRL, IA32_XSS};
use crate::exits::IA32_PRED_CMD;

verus! {

/// Of the MSRs that a partition's MSR policy can hold (hv-abi's `HANDLEABLE_MSRS`), a child's
/// accesses exit to IA32_XSS, IA32_PRED_CMD, IA32_DEBUGCTL, and IA32_SPEC_CTRL where hv doesn't
/// switch it, and to no other. So the glue's `child::Host::covered`, which asks the children's
/// filter (`ChildFilter::any_exits`) and the policy, is the policy's membership of exactly these,
/// as hv-virt's `lemma_route` assumes.
pub proof fn lemma_policy_exits(f: ChildFilter, i: int)
    requires
        0 <= i < HANDLEABLE_MSRS@.len(),
    ensures
        f.exits(HANDLEABLE_MSRS@[i]) <==> {
            let m = HANDLEABLE_MSRS@[i];
            ||| m == IA32_XSS || m == IA32_PRED_CMD || m == IA32_DEBUGCTL
            ||| m == IA32_SPEC_CTRL && !f.spec_ctrl
        },
{
    assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i == 8
        || i == 9 || i == 10 || i == 11 || i == 12 || i == 13 || i == 14 || i == 15 || i == 16);
}

/// Under hv's child controls, every register that a child reaches without an exit is switched on
/// every world switch, by the VM transitions or by hv, whether or not hv switches IA32_SPEC_CTRL
/// (`spec_ctrl`) (T6).
pub proof fn lemma_switched(c: VmcsControls, r: Reg, spec_ctrl: bool)
    requires
        child_controls(c),
        reachable(r, spec_ctrl),
    ensures
        switched(c, r, spec_ctrl),
{
}

/// hv's switches, in software and in the backend, and the VM transitions don't overlap, so hv never
/// loads a register that the VM entry then overwrites, nor saves one that the exit already saved.
pub proof fn lemma_disjoint(c: VmcsControls, r: Reg, spec_ctrl: bool)
    requires
        child_controls(c),
        software_switched(r) || backend_switched(r, spec_ctrl),
    ensures
        !entry_loads(c, r),
        !exit_saves(c, r),
{
}

/// Every MSR that a children's filter `f` lets a child access without an exit is switched on every
/// world switch, under hv's child controls, with IA32_SPEC_CTRL switched as `f` says (T6).
pub proof fn lemma_filter_switched(c: VmcsControls, f: ChildFilter, msr: u32, write: bool)
    requires
        child_controls(c),
        f.native(msr, write),
    ensures
        switched(c, Reg::Msr(msr), f.spec_ctrl),
{
    lemma_switched(c, Reg::Msr(msr), f.spec_ctrl);
}

} // verus!
