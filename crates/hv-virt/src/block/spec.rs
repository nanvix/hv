// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_hwspec::regs::{IA32_DEBUGCTL, IA32_EFER, IA32_PAT, Reg as HwReg, always_loaded_msr};
use hv_spec::prim::CpuId;

use crate::caps::Caps;

use super::ControlBlock;

verus! {

/// Where a control block stands with the CPUs, and whose VP it holds.
pub struct Placement {
    /// The physical address that names the block to the hardware.
    pub id: u64,
    /// The CPU on which the block is active (VMX: VMPTRLD loaded it there, and no VMCLEAR
    /// cleared it since; SVM: it ran there, and its clean bits weren't cleared since). A block
    /// moves to another CPU only after it's cleared (§4.4's VMCS migration).
    pub cpu: Option<CpuId>,
    /// An entry ran since the block was last cleared (VMX: its launch state is launched, so the
    /// next entry is VMRESUME).
    pub launched: bool,
    /// The block holds a child's VP, as the backend fixed when it created the block. Every entry
    /// of a child's block needs the intercepts that a child can't turn off
    /// (`Intercepts::child_safe`).
    pub child: bool,
}

pub spec const IA32_SPEC_CTRL: u32 = 0x48;

pub spec const IA32_XSS: u32 = 0xda0;

pub spec const IA32_STAR: u32 = 0xc000_0081;

pub spec const IA32_LSTAR: u32 = 0xc000_0082;

pub spec const IA32_CSTAR: u32 = 0xc000_0083;

pub spec const IA32_FMASK: u32 = 0xc000_0084;

pub spec const IA32_KERNEL_GS_BASE: u32 = 0xc000_0102;

pub spec const IA32_TSC_AUX: u32 = 0xc000_0103;

/// The XSAVE component of CET's user state: IA32_U_CET and IA32_PL3_SSP.
pub spec const CET_U: u8 = 11;

/// The XSAVE component of CET's supervisor state: IA32_PL0_SSP to IA32_PL2_SSP.
pub spec const CET_S: u8 = 12;

/// The registers that every backend switches (`ControlBlock::switches`), where `spec_ctrl` says
/// whether hv switches IA32_SPEC_CTRL: the general registers, RIP, RFLAGS, CR0 but its CD and NW,
/// CR2, CR3, CR4, DR0 to DR3, DR6, DR7, the segment and descriptor-table registers, the SYSENTER
/// MSRs, the FS and GS bases, IA32_DEBUGCTL, IA32_PAT, IA32_EFER, and IA32_SPEC_CTRL.
pub open spec fn backend_switched(r: HwReg, spec_ctrl: bool) -> bool {
    match r {
        HwReg::Gpr(n) => n < 16,
        HwReg::Dr(n) => n < 4 || n == 6,
        HwReg::Msr(index) => {
            ||| always_loaded_msr(index)
            ||| index == IA32_DEBUGCTL || index == IA32_PAT || index == IA32_EFER
            ||| index == IA32_SPEC_CTRL && spec_ctrl
        },
        HwReg::Cr0CacheControl | HwReg::Cr8 | HwReg::Xcr0 | HwReg::Xstate(_) | HwReg::Ssp => false,
        _ => true,
    }
}

/// The registers that every backend leaves alone (`ControlBlock::untouched`), so that hv can switch
/// them around a child's runs: XCR0, the XSAVE components but CET's, which children don't have,
/// IA32_TSC_AUX, and IA32_XSS.
pub open spec fn backend_untouched(r: HwReg) -> bool {
    match r {
        HwReg::Xcr0 => true,
        HwReg::Xstate(i) => i != CET_U && i != CET_S,
        HwReg::Msr(index) => index == IA32_TSC_AUX || index == IA32_XSS,
        _ => false,
    }
}

/// The SYSCALL MSRs, IA32_STAR, IA32_LSTAR, IA32_CSTAR, and IA32_FMASK, whose indices follow each
/// other, and IA32_KERNEL_GS_BASE, which one backend switches and the other leaves alone
/// (`ControlBlock::switches_syscall`).
pub open spec fn syscall_msr(r: HwReg) -> bool {
    match r {
        HwReg::Msr(index) => IA32_STAR <= index <= IA32_FMASK || index == IA32_KERNEL_GS_BASE,
        _ => false,
    }
}

/// Every CPU with `caps` accepts `b`'s controls (`Processor::lemma_controls_ok`): the root of the
/// nested tables is 4-KByte aligned and addressable, the VP's tag is one that the CPUs have, the
/// CPUs allow the intercepts, NMIs exit (which the NMI window needs, VMX: virtual NMIs), hv arms
/// the guest timer only where there is one, and the filter that `b` holds is usable
/// (`ControlBlock::filter_ok`). It reads only the view's controls and
/// the filter, so the setters of the guest's state keep it.
pub open spec fn controls_wf<B: ControlBlock>(b: &B, caps: Caps) -> bool {
    let g = b.guest();
    &&& g.nested_root % 4096 == 0 && g.nested_root >> caps.phys_width == 0
    &&& 1 <= g.vp_tag <= caps.max_vp_tag
    &&& caps.allows(g.intercepts) && g.intercepts.nmi
    &&& g.timer is Some ==> caps.time_bound is GuestTimer
    &&& b.filter_ok(caps)
}

} // verus!
