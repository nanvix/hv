// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The register file across VM transitions (SDM Vol. 3C §29.3.2, §30.3, §30.5): which registers
//! a VM entry loads from the guest-state area, which a VM exit saves there and then overwrites
//! with host or fixed values, and which neither touches, so that software has to switch them
//! on a world switch (T6).
//!
//! The model covers VMCS configurations within `vmx::controls::controls_modeled`. A register
//! that a transition loads only in part, such as IA32_EFER without the "load IA32_EFER"
//! controls, counts as not loaded, so the parts that keep their values are switched by software.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::vmx::controls::*;

verus! {

/// A segment register.
pub enum SegmentReg {
    Es,
    Cs,
    Ss,
    Ds,
    Fs,
    Gs,
    Ldtr,
    Tr,
}

/// An architectural register, or a group of registers that VM transitions treat alike.
pub enum Reg {
    /// A general-purpose register, by its encoding: 0 RAX, 1 RCX, 2 RDX, 3 RBX, 4 RSP, 5 RBP,
    /// 6 RSI, 7 RDI, and 8 to 15 R8 to R15.
    Gpr(u8),
    Rip,
    Rflags,
    /// CR0 except NW and CD (bits 29 and 30).
    Cr0,
    /// CR0.NW and CR0.CD, which VMX transitions never change (§29.3.2.1, §30.5.1).
    Cr0CacheControl,
    Cr2,
    Cr3,
    Cr4,
    /// CR8, the task-priority register.
    Cr8,
    /// DR0 to DR3 and DR6, by number.
    Dr(u8),
    Dr7,
    /// A segment register: its selector, whether it's usable, and, if it is, its base, limit,
    /// and access rights. VM entries leave most other fields of an unusable segment undefined,
    /// and VM exits leave LDTR unusable with its other fields undefined (§29.3.2.2, §30.5.2), but
    /// software can't observe them: every use of an unusable segment faults or, in 64-bit mode,
    /// ignores them. The FS and GS bases are also the IA32_FS_BASE and IA32_GS_BASE MSRs.
    Segment(SegmentReg),
    Gdtr,
    Idtr,
    Xcr0,
    /// An XSAVE-managed state component, by its bit in XCR0 and IA32_XSS, such as 0 for x87
    /// state, 1 for SSE state, 2 for AVX state, and 9 for PKRU (SDM Vol. 1 §13.1).
    Xstate(u8),
    /// The shadow-stack pointer.
    Ssp,
    /// An MSR, by index.
    Msr(u32),
}

/// The mode that software runs in, as far as the general registers depend on it (SDM Vol. 1 §3.1.1;
/// APM Vol. 2 §1.3).
pub enum Mode {
    /// 64-bit mode.
    Long64,
    /// Compatibility mode: IA-32e mode without CS.L.
    Compatibility,
    /// Any mode outside IA-32e mode (AMD: long mode), such as protected mode or real mode.
    Legacy,
}

/// The part of general register `n`, which holds `x`, that neither manual leaves undefined for
/// software in mode `m` (SDM Vol. 1 §3.4.1.1; APM Vol. 1 §3.1.2.4 and Vol. 3 §B.1):
/// - in 64-bit mode, all of it;
/// - in compatibility mode, bits 31:0, since "the upper 32 bits of any general-purpose register are
///   not preserved when switching from 64-bit mode to a 32-bit mode";
/// - in legacy mode, bits 31:0 of the first eight, and nothing of R8 to R15, which are "undefined
///   after transitions from 64-bit mode through compatibility mode to legacy or real mode" and
///   back.
///
/// The model says nothing of the rest, neither of what software finds there nor of what it leaves.
/// In compatibility mode, that leaves out something that 64-bit software may count on while its
/// 32-bit code runs: the SDM also says that R8 to R15 "are preserved across transitions from 64-bit
/// mode into compatibility mode then back into 64-bit mode". The APM says of all 16 only that their
/// upper halves aren't preserved, which implies that the lower ones are, as this has it.
pub open spec fn gpr_held(m: Mode, n: u8, x: u64) -> u64 {
    match m {
        Mode::Long64 => x,
        Mode::Compatibility => x & 0xffff_ffff,
        Mode::Legacy => if n < 8 {
            x & 0xffff_ffff
        } else {
            0
        },
    }
}

pub spec const IA32_SYSENTER_CS: u32 = 0x174;

pub spec const IA32_SYSENTER_ESP: u32 = 0x175;

pub spec const IA32_SYSENTER_EIP: u32 = 0x176;

pub spec const IA32_DEBUGCTL: u32 = 0x1d9;

pub spec const IA32_PAT: u32 = 0x277;

pub spec const IA32_RTIT_CTL: u32 = 0x570;

pub spec const IA32_BNDCFGS: u32 = 0xd90;

pub spec const IA32_LBR_CTL: u32 = 0x14ce;

pub spec const IA32_EFER: u32 = 0xc000_0080;

pub spec const IA32_FS_BASE: u32 = 0xc000_0100;

pub spec const IA32_GS_BASE: u32 = 0xc000_0101;

/// Whether VM transitions always load MSR `index` from the VMCS: the SYSENTER MSRs and the FS
/// and GS bases (§29.3.2.1, §30.5.1).
pub open spec fn always_loaded_msr(index: u32) -> bool {
    ||| index == IA32_SYSENTER_CS || index == IA32_SYSENTER_ESP || index == IA32_SYSENTER_EIP
    ||| index == IA32_FS_BASE || index == IA32_GS_BASE
}

/// Whether register `r` is one of those that every VM transition loads and every VM exit
/// saves: RSP, RIP, RFLAGS, CR0 (except NW and CD), CR3, CR4, the segment registers, GDTR, and
/// IDTR (§29.3.2, §30.3, §30.5).
pub open spec fn always_switched(r: Reg) -> bool {
    match r {
        Reg::Gpr(n) => n == 4,
        Reg::Rip | Reg::Rflags | Reg::Cr0 | Reg::Cr3 | Reg::Cr4 => true,
        Reg::Segment(_) | Reg::Gdtr | Reg::Idtr => true,
        Reg::Msr(index) => always_loaded_msr(index),
        _ => false,
    }
}

/// Whether a VM entry with controls `c` loads register `r` from the guest-state area: besides
/// the always-switched registers, DR7 and IA32_DEBUGCTL with "load debug controls", and IA32_PAT
/// and IA32_EFER with their "load" VM-entry controls (§29.3.2).
pub open spec fn entry_loads(c: VmcsControls, r: Reg) -> bool {
    ||| always_switched(r)
    ||| r == Reg::Dr7 && c.load_debug_controls()
    ||| r == Reg::Msr(IA32_DEBUGCTL) && c.load_debug_controls()
    ||| r == Reg::Msr(IA32_PAT) && c.entry_load_pat()
    ||| r == Reg::Msr(IA32_EFER) && c.entry_load_efer()
}

/// Whether a VM exit with controls `c` saves register `r` into the guest-state area: besides
/// the always-switched registers, CR0.NW and CR0.CD, with the rest of CR0; DR7 and IA32_DEBUGCTL
/// with "save debug controls"; IA32_PAT and IA32_EFER with their "save" VM-exit controls; and
/// IA32_BNDCFGS, IA32_RTIT_CTL, and IA32_LBR_CTL with their "clear" VM-exit controls, before it
/// clears them (§30.3). A processor that supports those three controls may save the MSRs with
/// the controls 0 too; the model claims only the saves that the settings guarantee, which is
/// enough, as no modeled VM entry loads those MSRs.
pub open spec fn exit_saves(c: VmcsControls, r: Reg) -> bool {
    ||| always_switched(r)
    ||| r == Reg::Cr0CacheControl
    ||| r == Reg::Dr7 && c.save_debug_controls()
    ||| r == Reg::Msr(IA32_DEBUGCTL) && c.save_debug_controls()
    ||| r == Reg::Msr(IA32_PAT) && c.save_pat()
    ||| r == Reg::Msr(IA32_EFER) && c.save_efer()
    ||| r == Reg::Msr(IA32_BNDCFGS) && c.clear_bndcfgs()
    ||| r == Reg::Msr(IA32_RTIT_CTL) && c.clear_rtit_ctl()
    ||| r == Reg::Msr(IA32_LBR_CTL) && c.clear_lbr_ctl()
}

/// Whether a VM exit with controls `c` overwrites register `r`, with a host-state field or a
/// fixed value, so that the guest's value doesn't survive in it (§30.5, Table 27-14): the
/// always-switched registers; DR7, set to 400H; IA32_DEBUGCTL, cleared; IA32_PAT and IA32_EFER
/// with their "load" VM-exit controls; and IA32_BNDCFGS, IA32_RTIT_CTL, and IA32_LBR_CTL with
/// their "clear" VM-exit controls.
pub open spec fn exit_overwrites(c: VmcsControls, r: Reg) -> bool {
    ||| always_switched(r)
    ||| r == Reg::Dr7 || r == Reg::Msr(IA32_DEBUGCTL)
    ||| r == Reg::Msr(IA32_PAT) && c.exit_load_pat()
    ||| r == Reg::Msr(IA32_EFER) && c.exit_load_efer()
    ||| r == Reg::Msr(IA32_BNDCFGS) && c.clear_bndcfgs()
    ||| r == Reg::Msr(IA32_RTIT_CTL) && c.clear_rtit_ctl()
    ||| r == Reg::Msr(IA32_LBR_CTL) && c.clear_lbr_ctl()
}

} // verus!
