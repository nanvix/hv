// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_hwspec::regs::*;
use hv_hwspec::vmx::controls::VmcsControls;

use super::ChildFilter;
use super::spec::*;

verus! {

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
