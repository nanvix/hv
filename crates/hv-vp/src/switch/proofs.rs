// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::policy::{
    HANDLEABLE_MSRS, MSR_GUEST_OS_ID, MSR_HYPERCALL, MSR_REFERENCE_TSC, MSR_TIME_REF_COUNT,
    MSR_TSC_FREQUENCY, MSR_VP_INDEX,
};
use hv_hwspec::regs::*;
use hv_hwspec::vmx::controls::VmcsControls;
use hv_virt::filter::FilterPolicy;

use super::spec::*;
use super::{ChildFilter, IA32_SPEC_CTRL, IA32_XSS};
use crate::child::mtrr::spec::answered;
use crate::exits::IA32_PRED_CMD;

verus! {

/// Of the MSRs that a partition's MSR policy can hold (hv-abi's `HANDLEABLE_MSRS`), a child's
/// accesses exit to IA32_XSS, IA32_PRED_CMD, IA32_DEBUGCTL, IA32_SPEC_CTRL where hv doesn't switch
/// it, the fast paths' synthetic MSRs, and fast path 5's, which hv answers in the run
/// (`child::mtrr::answered`), and to no other. So the glue's `child::Host::covered`, which asks the
/// children's filter (`ChildFilter::any_exits`) and the policy, is the policy's membership of
/// exactly these, as hv-virt's `lemma_route` assumes.
pub proof fn lemma_policy_exits(f: ChildFilter, i: int)
    requires
        0 <= i < HANDLEABLE_MSRS@.len(),
    ensures
        f.exits(HANDLEABLE_MSRS@[i]) <==> {
            let m = HANDLEABLE_MSRS@[i];
            ||| m == IA32_XSS || m == IA32_PRED_CMD || m == IA32_DEBUGCTL
            ||| m == IA32_SPEC_CTRL && !f.spec_ctrl
            ||| m == MSR_GUEST_OS_ID || m == MSR_HYPERCALL
            ||| m == MSR_VP_INDEX || m == MSR_TSC_FREQUENCY
            ||| m == MSR_TIME_REF_COUNT || m == MSR_REFERENCE_TSC
            ||| answered(m)
        },
{
    reveal(answered);
    if i < 23 {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i
            == 8 || i == 9 || i == 10 || i == 11 || i == 12 || i == 13 || i == 14 || i == 15 || i
            == 16 || i == 17 || i == 18 || i == 19 || i == 20 || i == 21 || i == 22);
    } else {
        assert(i == 23 || i == 24 || i == 25 || i == 26 || i == 27 || i == 28 || i == 29 || i == 30
            || i == 31 || i == 32 || i == 33 || i == 34 || i == 35 || i == 36 || i == 37 || i == 38
            || i == 39 || i == 40 || i == 41 || i == 42 || i == 43 || i == 44 || i == 45 || i == 46
            || i == 47 || i == 48 || i == 49 || i == 50 || i == 51 || i == 52);
    }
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

/// A child's reads and writes of the local APIC's MSRs (`apic_msr`) all exit, whether or not hv
/// switches IA32_SPEC_CTRL: no world switch saves or loads them, so the children's filter `f` lets
/// none through. hv then decides what each access does (hv-virt's `route`), as it does for CR8,
/// whose accesses exit for every child too (hv-virt's `Intercepts::child_safe`). A stage B VP's
/// vLAPIC takes them (docs/architecture/vlapic.md, "Running a stage B VP").
pub proof fn lemma_apic_msrs_exit(f: ChildFilter, msr: u32, write: bool)
    requires
        apic_msr(msr),
    ensures
        !f.native(msr, write),
        (f.view().msr)(msr, write),
{
}

} // verus!
