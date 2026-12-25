// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_hwspec::regs::*;
use hv_spec::abi::decode::{le_u32, le_u64};
use hv_spec::abi::xsave::xcomp_bv;
use hv_virt::block::ControlBlock;
use hv_virt::filter::spec::Filter;
use hv_virt::processor::Processor;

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
/// hv switches IA32_SPEC_CTRL. Its filter lets it read and write the SYSENTER MSRs, the FS and GS
/// bases, IA32_PAT, IA32_EFER, IA32_SPEC_CTRL where hv switches it, the SYSCALL MSRs,
/// IA32_KERNEL_GS_BASE, and IA32_TSC_AUX, and read IA32_DEBUGCTL, whose writes exit. XSAVES and
/// XRSTORS use IA32_XSS. Every other MSR access exits. The list names each MSR rather than refer to
/// what hv switches, so that one that hv no longer switched would fail `proofs::lemma_switched`.
///
/// It leaves out three that instructions use without an access. The TSC, which RDTSC reads, is the
/// CPU's clock: hv offsets it, and never switches it. In IA32_PASID, which ENQCMD uses, and in the
/// address masks of AMD's breakpoints, no partition can leave a value: the root's MSR policy
/// refuses them, and its IA32_XSS can't enable PASID.
pub open spec fn reachable_msr(index: u32, spec_ctrl: bool) -> bool {
    ||| always_loaded_msr(index)
    ||| index == IA32_PAT || index == IA32_EFER || index == IA32_DEBUGCTL
    ||| index == IA32_SPEC_CTRL && spec_ctrl
    ||| index == IA32_STAR || index == IA32_LSTAR || index == IA32_CSTAR || index == IA32_FMASK
    ||| index == IA32_KERNEL_GS_BASE || index == IA32_TSC_AUX || index == IA32_XSS
}

/// A guest with filter `f` reaches IA32_SPEC_CTRL without an exit, if at all, only on a CPU `on`
/// that switches it (hv-virt's `Processor::switches_spec_ctrl`), so its value never stays there for
/// hv or for another guest (T6).
#[verifier::opaque]
pub open spec fn spec_ctrl_apart<P: Processor>(f: Filter, on: P::On) -> bool {
    f.reaches(IA32_SPEC_CTRL) ==> P::switches_spec_ctrl(on)
}

/// Whether MSR `index` is one of `SWITCHED_MSRS` (`proofs::lemma_switched_msrs`).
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

/// Whether a child's instructions use register `r` without an exit, where `spec_ctrl` says whether
/// hv switches IA32_SPEC_CTRL. Accesses to CR8 exit, hv owns CR0.CD and CR0.NW, so the child reads
/// them from its CR0 shadow, and the shadow-stack pointer belongs to CET, which children don't
/// have. This is a definition: the children's filter ties it down for the MSRs that it lets through
/// (`proofs::lemma_filter_switched`), and no proof does for the other registers.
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

/// The first place in `SWITCHED_MSRS` that hv-vp has to switch around the runs of a child of
/// backend `B`: 0, or the place after the SYSCALL MSRs and IA32_KERNEL_GS_BASE where the backend
/// switches those (`ControlBlock::switches_syscall`). `msrs::enter` and `msrs::leave` start where
/// hv's DispatchVp glue tells them to, and nothing ties that place to this one yet (#3026).
pub open spec fn first_msr<B: ControlBlock>() -> int {
    if B::switches_syscall() {
        5
    } else {
        0
    }
}

/// Whether hv-vp switches register `r` around the runs of a child of backend `B`, loading the
/// child's value before the first and saving it after the last: XCR0, a child's XSAVE components,
/// and `SWITCHED_MSRS` from `first_msr` on.
pub open spec fn software_switched<B: ControlBlock>(r: Reg) -> bool {
    match r {
        Reg::Xcr0 => true,
        Reg::Xstate(i) => child_xstate(i),
        Reg::Msr(index) => exists|slot: int|
            first_msr::<B>() <= slot < 7 && #[trigger] SWITCHED_MSRS@[slot] == index,
        _ => false,
    }
}

/// T6's obligation on a world switch of backend `B`, for register `r`, where `spec_ctrl` says
/// whether hv switches IA32_SPEC_CTRL: the backend or hv-vp switches it, so that neither a child's
/// value reaches another partition nor another partition's value reaches the child. It names who
/// does, and doesn't say that they do (`ControlBlock::switches`).
pub open spec fn switched<B: ControlBlock>(r: Reg, spec_ctrl: bool) -> bool {
    B::switches(r, spec_ctrl) || software_switched::<B>(r)
}

} // verus!
