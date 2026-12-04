// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_virt::guest::{Reg, Segment};

use super::Loc;

verus! {

/// The segment register `k` places after ES in the TLFS order: ES, CS, SS, DS, FS, GS, LDTR, and
/// TR.
pub open spec fn segment_at(k: int) -> Segment {
    if k == 0 {
        Segment::Es
    } else if k == 1 {
        Segment::Cs
    } else if k == 2 {
        Segment::Ss
    } else if k == 3 {
        Segment::Ds
    } else if k == 4 {
        Segment::Fs
    } else if k == 5 {
        Segment::Gs
    } else if k == 6 {
        Segment::Ldtr
    } else {
        Segment::Tr
    }
}

/// Where a VP's record holds register `n`, by its TLFS name (`regs::locate`). The registers that
/// v0 holds at zero, and the names that it doesn't know, are nowhere (`Loc::Zero`).
pub open spec fn loc(n: nat) -> Loc {
    if n == name::CR0.0 {
        Loc::Cr0
    } else if n == name::CR4.0 {
        Loc::Cr4
    } else if name::RAX.0 <= n <= name::R15.0 {
        Loc::Block(Reg::Gpr((n - name::RAX.0) as u8))
    } else if n == name::RIP.0 {
        Loc::Block(Reg::Rip)
    } else if n == name::RFLAGS.0 {
        Loc::Block(Reg::Rflags)
    } else if n == name::CR2.0 {
        Loc::Block(Reg::Cr2)
    } else if n == name::CR3.0 {
        Loc::Block(Reg::Cr3)
    } else if name::DR0.0 <= n <= name::DR3.0 {
        Loc::Block(Reg::Dr((n - name::DR0.0) as u8))
    } else if n == name::DR6.0 {
        Loc::Block(Reg::Dr6)
    } else if n == name::DR7.0 {
        Loc::Block(Reg::Dr7)
    } else if n == name::EFER.0 {
        Loc::Block(Reg::Efer)
    } else if n == name::PAT.0 {
        Loc::Block(Reg::Pat)
    } else if n == name::SYSENTER_CS.0 {
        Loc::Block(Reg::SysenterCs)
    } else if n == name::SYSENTER_EIP.0 {
        Loc::Block(Reg::SysenterEip)
    } else if n == name::SYSENTER_ESP.0 {
        Loc::Block(Reg::SysenterEsp)
    } else if n == name::PENDING_DEBUG_EXCEPTION.0 {
        Loc::Block(Reg::PendingDebug)
    } else if name::ES.0 <= n <= name::TR.0 {
        Loc::Segment(segment_at(n - name::ES.0))
    } else if n == name::IDTR.0 {
        Loc::Table(false)
    } else if n == name::GDTR.0 {
        Loc::Table(true)
    } else if n == name::INTERRUPT_STATE.0 {
        Loc::Interrupt
    } else if n == name::STAR.0 {
        Loc::Msr(0)
    } else if n == name::LSTAR.0 {
        Loc::Msr(1)
    } else if n == name::CSTAR.0 {
        Loc::Msr(2)
    } else if n == name::SFMASK.0 {
        Loc::Msr(3)
    } else if n == name::KERNEL_GS_BASE.0 {
        Loc::Msr(4)
    } else if n == name::TSC_AUX.0 {
        Loc::Msr(5)
    } else if n == name::XSS.0 {
        Loc::Msr(6)
    } else if n == name::MTRR_DEF_TYPE.0 {
        Loc::Mtrr(0)
    } else if name::MTRR_PHYS_BASE0.0 <= n <= name::MTRR_PHYS_BASE0.0 + 7 {
        Loc::Mtrr((1 + n - name::MTRR_PHYS_BASE0.0) as usize)
    } else if name::MTRR_PHYS_MASK0.0 <= n <= name::MTRR_PHYS_MASK0.0 + 7 {
        Loc::Mtrr((9 + n - name::MTRR_PHYS_MASK0.0) as usize)
    } else if name::MTRR_FIX64K_00000.0 <= n <= name::MTRR_FIX64K_00000.0 + 10 {
        Loc::Mtrr((17 + n - name::MTRR_FIX64K_00000.0) as usize)
    } else if name::XMM0.0 <= n <= name::XMM0.0 + 15 {
        Loc::Xmm((n - name::XMM0.0) as usize)
    } else if n == name::CR8.0 {
        Loc::Cr8
    } else if n == name::XFEM.0 {
        Loc::Xcr0
    } else if n == name::PENDING_INTERRUPTION.0 {
        Loc::Pending
    } else if n == name::PENDING_EVENT0.0 {
        Loc::Event
    } else {
        Loc::Zero
    }
}

/// The control block's registers that `Loc::Block` names: the general registers, RIP, RFLAGS,
/// CR2, CR3, the debug registers, the pending debug exceptions, EFER, PAT, and the SYSENTER MSRs,
/// but none that another kind of place reaches.
pub open spec fn plain(r: Reg) -> bool {
    match r {
        Reg::Gpr(k) => k < 16,
        Reg::Dr(k) => k < 4,
        Reg::Rip
        | Reg::Rflags
        | Reg::Cr2
        | Reg::Cr3
        | Reg::Dr6
        | Reg::Dr7
        | Reg::PendingDebug
        | Reg::Efer
        | Reg::Pat
        | Reg::SysenterCs
        | Reg::SysenterEip
        | Reg::SysenterEsp => true,
        _ => false,
    }
}

/// `l` is a place where `loc` puts some register.
pub open spec fn placed(l: Loc) -> bool {
    match l {
        Loc::Block(r) => plain(r),
        Loc::Msr(k) => k < 7,
        Loc::Mtrr(k) => k < 28,
        Loc::Xmm(k) => k < 16,
        _ => true,
    }
}

} // verus!
