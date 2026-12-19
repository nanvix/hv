// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_hwspec::regs::*;
use hv_hwspec::vmx::controls::VmcsControls;
use hv_spec::abi::decode::{le_u32, le_u64};
use hv_spec::abi::xsave::xcomp_bv;

use super::*;

verus! {

/// The XSAVE header and MXCSR of a VP's area of components `e` are ones that XRSTORS takes, as
/// hv-spec's `xsave::area_valid` reads them: XCOMP_BV names the compacted format of `e`, XSTATE_BV
/// holds only components of `e`, the header's other bytes are zero, and MXCSR sets no reserved bit.
pub open spec fn header_ok(e: u64, area: Seq<u8>) -> bool {
    &&& le_u64(area, 520) == xcomp_bv(e)
    &&& le_u64(area, 512) & !e == 0
    &&& forall|k: int| 528 <= k < 576 ==> area[k] == 0
    &&& le_u32(area, 24) & 0xffff_0000 == 0
}

/// Whether XSAVE component `i` is one that a child may enable (`CHILD_XSTATE`).
pub open spec fn child_xstate(i: u8) -> bool {
    i < 64 && CHILD_XSTATE & (1u64 << i) != 0
}

/// Whether a child's instructions use MSR `index` without an exit, where `spec_ctrl` says whether
/// hv switches IA32_SPEC_CTRL. Its filter lets it read and write the MSRs that VM transitions
/// switch (the SYSENTER MSRs, the FS and GS bases, and, with hv's child controls, IA32_PAT and
/// IA32_EFER), IA32_SPEC_CTRL where hv switches it, and `SWITCHED_MSRS` other than IA32_XSS, and
/// read IA32_DEBUGCTL, whose writes exit. XSAVES and XRSTORS use IA32_XSS. Every other MSR access
/// exits.
pub open spec fn reachable_msr(index: u32, spec_ctrl: bool) -> bool {
    ||| always_loaded_msr(index)
    ||| index == IA32_PAT || index == IA32_EFER || index == IA32_DEBUGCTL
    ||| index == IA32_SPEC_CTRL && spec_ctrl
    ||| software_msr(index)
}

/// Whether hv switches MSR `index` in software (`SWITCHED_MSRS`).
pub open spec fn software_msr(index: u32) -> bool {
    ||| index == IA32_STAR || index == IA32_LSTAR || index == IA32_CSTAR || index == IA32_FMASK
    ||| index == IA32_KERNEL_GS_BASE || index == IA32_TSC_AUX || index == IA32_XSS
}

/// Whether MSR `index` is one of the local APIC's: IA32_APIC_BASE (1BH), IA32_TSC_DEADLINE
/// (6E0H), or an x2APIC register (800H to BFFH, hv-hwspec's `lapic::mode::apic_msr`).
pub open spec fn apic_msr(index: u32) -> bool {
    ||| index == hv_hwspec::msr::IA32_APIC_BASE || index == 0x6e0
    ||| hv_hwspec::lapic::mode::apic_msr(index)
}

/// Whether the backend switches register `r` at every entry and exit, beside the VM transitions:
/// IA32_SPEC_CTRL, in hv-vmx's entry and exit stub, where hv switches it (`spec_ctrl`: wherever
/// the CPUs have it), and CR2, DR0 to DR3, and DR6, which no VM transition switches, in hv-vmx's
/// `run`: it loads a child's into the processor before each of the child's entries and saves them
/// after the exit, and the root gets its own back at its next entry (`run::SoftSwitch`).
pub open spec fn backend_switched(r: Reg, spec_ctrl: bool) -> bool {
    match r {
        Reg::Msr(index) => index == IA32_SPEC_CTRL && spec_ctrl,
        Reg::Cr2 => true,
        Reg::Dr(n) => n < 4 || n == 6,
        _ => false,
    }
}

/// Whether a child's instructions use register `r` without an exit, where `spec_ctrl` says whether
/// hv switches IA32_SPEC_CTRL. Accesses to CR8 exit, hv owns CR0.CD and CR0.NW, so the child reads
/// them from its CR0 shadow, and the shadow-stack pointer belongs to CET, which children don't
/// have.
pub open spec fn reachable(r: Reg, spec_ctrl: bool) -> bool {
    match r {
        Reg::Gpr(n) => n < 16,
        Reg::Dr(n) => n < 4 || n == 6,
        Reg::Xstate(i) => child_xstate(i),
        Reg::Msr(index) => reachable_msr(index, spec_ctrl),
        Reg::Cr0CacheControl | Reg::Cr8 | Reg::Ssp => false,
        _ => true,
    }
}

/// Whether hv switches register `r` in software, saving it at the end of a run and loading the
/// next partition's before its entry: the general registers other than RSP, XCR0, a child's XSAVE
/// components, and `SWITCHED_MSRS`.
pub open spec fn software_switched(r: Reg) -> bool {
    match r {
        Reg::Gpr(n) => n < 16 && n != 4,
        Reg::Xcr0 => true,
        Reg::Xstate(i) => child_xstate(i),
        Reg::Msr(index) => software_msr(index),
        _ => false,
    }
}

/// Whether VM transitions with controls `c` switch register `r` by themselves: a VM entry loads
/// the child's value from the guest-state area, and a VM exit saves it there and then overwrites
/// it with the host's.
pub open spec fn transitions_switch(c: VmcsControls, r: Reg) -> bool {
    entry_loads(c, r) && exit_saves(c, r) && exit_overwrites(c, r)
}

/// hv's child controls load and save the debug controls, IA32_PAT, and IA32_EFER, on VM entry and
/// on VM exit alike.
pub open spec fn child_controls(c: VmcsControls) -> bool {
    &&& c.load_debug_controls() && c.save_debug_controls()
    &&& c.entry_load_pat() && c.save_pat() && c.exit_load_pat()
    &&& c.entry_load_efer() && c.save_efer() && c.exit_load_efer()
}

/// T6's obligation on a world switch, for register `r`, where `spec_ctrl` says whether hv switches
/// IA32_SPEC_CTRL: the VM transitions, the backend, or hv's software switch it, so that neither a
/// child's value reaches another partition nor another partition's value reaches the child.
pub open spec fn switched(c: VmcsControls, r: Reg, spec_ctrl: bool) -> bool {
    transitions_switch(c, r) || backend_switched(r, spec_ctrl) || software_switched(r)
}

} // verus!
