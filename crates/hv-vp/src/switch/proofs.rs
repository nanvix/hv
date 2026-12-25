// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::policy::{
    HANDLEABLE_MSRS, MSR_GUEST_OS_ID, MSR_HYPERCALL, MSR_REFERENCE_TSC, MSR_TIME_REF_COUNT,
    MSR_TSC_FREQUENCY, MSR_VP_INDEX,
};
use hv_hwspec::regs::*;
use hv_virt::block::ControlBlock;
use hv_virt::block::spec::{CET_S, CET_U};
use hv_virt::filter::FilterPolicy;
use hv_virt::filter::spec::Filter;
use hv_virt::held::software;
use hv_virt::processor::Processor;

use super::spec::*;
use super::view::msr_slot;
use super::{
    CHILD_XSTATE, ChildFilter, IA32_CSTAR, IA32_FMASK, IA32_KERNEL_GS_BASE, IA32_LSTAR,
    IA32_SPEC_CTRL, IA32_STAR, IA32_TSC_AUX, IA32_XSS, SWITCHED_MSRS, children_filter,
};
use crate::child::mtrr::spec::answered;
use crate::exits::IA32_PRED_CMD;
use crate::vps::blocks::{Blocks, filtered};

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

/// The list of `software_msr` and the array that hv's switch goes through, `SWITCHED_MSRS`, name
/// the same MSRs, and a record keeps each one's value at its place in the array (`view::msr_slot`).
pub proof fn lemma_switched_msrs()
    ensures
        forall|index: u32| #[trigger]
            software_msr(index) ==> 0 <= msr_slot(index) < 7 && SWITCHED_MSRS@[msr_slot(index)]
                == index,
        forall|slot: int|
            0 <= slot < 7 ==> software_msr(#[trigger] SWITCHED_MSRS@[slot]) && msr_slot(
                SWITCHED_MSRS@[slot],
            ) == slot,
{
    let m = SWITCHED_MSRS@;
    assert(m[0] == IA32_STAR && m[1] == IA32_LSTAR && m[2] == IA32_CSTAR && m[3] == IA32_FMASK);
    assert(m[4] == IA32_KERNEL_GS_BASE && m[5] == IA32_TSC_AUX && m[6] == IA32_XSS);
}

/// On either backend, every register that a child reaches without an exit is one that the backend
/// or hv-vp switches, whether or not hv switches IA32_SPEC_CTRL (`spec_ctrl`) (T6).
pub proof fn lemma_switched<B: ControlBlock>(r: Reg, spec_ctrl: bool)
    requires
        reachable(r, spec_ctrl),
    ensures
        switched::<B>(r, spec_ctrl),
{
    B::lemma_switches(r, spec_ctrl);
    lemma_switched_msrs();
}

/// No register is both the backend's and hv-vp's, and the backend's entries and exits leave hv-vp's
/// alone: the guest finds in them what hv-vp loaded, and hv-vp saves from them what the guest left. And
/// a token tells what the CPU holds in each (hv-virt's `held::software`).
pub proof fn lemma_disjoint<B: ControlBlock>(r: Reg, spec_ctrl: bool)
    requires
        software_switched::<B>(r),
    ensures
        B::untouched(r),
        !B::switches(r, spec_ctrl),
        software(r),
{
    B::lemma_switches(r, spec_ctrl);
    lemma_switched_msrs();
    assert(!child_xstate(CET_U) && !child_xstate(CET_S)) by (compute);
    if let Reg::Xstate(i) = r {
        assert(CHILD_XSTATE == 0x2e7) by (compute_only);
        assert(i < 64 && 0x2e7u64 & (1u64 << i) != 0 ==> i <= 2 || 5 <= i <= 7 || i == 9)
            by (bit_vector);
    }
}

/// Every MSR that a children's filter `f` lets a child access without an exit is one that the
/// backend or hv-vp switches, on either backend, with IA32_SPEC_CTRL switched as `f` says (T6).
/// It asks the filter itself, and not `ChildFilter::native`, which the filter is written with.
pub proof fn lemma_filter_switched<B: ControlBlock>(f: ChildFilter, msr: u32, write: bool)
    requires
        !(f.view().msr)(msr, write),
    ensures
        switched::<B>(Reg::Msr(msr), f.spec_ctrl),
{
    lemma_switched::<B>(Reg::Msr(msr), f.spec_ctrl);
}

/// A child's writes of IA32_XSS exit, under each filter `f` that hv gives a child
/// (`children_filter`).
pub proof fn lemma_xss_exits(f: Filter)
    requires
        children_filter(f),
    ensures
        (f.msr)(IA32_XSS, true),
{
    reveal(children_filter);
}

/// A child whose filter `f` is the one that `M` gives every child (`Blocks::filter`) reaches
/// IA32_SPEC_CTRL only on a CPU that switches the MSR (`spec_ctrl_apart`), if CPU `on` does
/// wherever that filter lets the children reach it.
pub proof fn lemma_spec_ctrl_apart<P: Processor, M: Blocks<P::Block>>(f: Filter, on: P::On)
    requires
        filtered::<P::Block, M>(f),
        M::filter().spec_ctrl ==> P::switches_spec_ctrl(on),
    ensures
        spec_ctrl_apart::<P>(f, on),
{
    reveal(filtered);
    reveal(spec_ctrl_apart);
}

/// Every access of a child's to a port exits, whatever the port and the access's size, under each
/// filter `f` that hv gives a child (`children_filter`). So no child reaches a device of the root's,
/// or puts the machine to sleep, through a port by itself (T3): hv hands each access to the child's
/// VMM (hv-virt's `route`). Every child's block has such a filter (`record::spec::child_exits`),
/// and the processor exits by the block's filter (each backend's `lemma_filter_exits`).
pub proof fn lemma_ports_exit(f: Filter, port: u16, size: u8)
    requires
        children_filter(f),
    ensures
        (f.port)(port),
        f.port_io_exits(port, size),
{
    reveal(children_filter);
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
