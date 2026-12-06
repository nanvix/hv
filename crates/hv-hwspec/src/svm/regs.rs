// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The register file across SVM's world switches (APM Vol. 2 §15.5.1, §15.5.2, §15.6): which
//! registers VMRUN loads from the VMCB's state-save area, which #VMEXIT saves there and then
//! reloads with the host's values, which VMLOAD and VMSAVE move, and which none of them touches,
//! so that software has to switch them on a world switch (T6). It uses `regs::Reg`, as VMX's model
//! does. What #VMEXIT saves is defined only where `svm::exit` says so: not after a shutdown or
//! VMEXIT_INVALID (`exit::save_defined`), nor RIP after an intercepted #DF (`exit::rip_defined`).
//!
//! The model covers VMCBs that `svm::vmrun::vmcb_modeled` allows, so with nested paging and
//! without LBR virtualization. A register that a switch moves only in part counts as not moved,
//! so that software switches the parts that keep their values: #VMEXIT disables DR7's breakpoints
//! but keeps its other bits (§15.6). CET's state is left out: the VMCB holds S_CET, SSP, and
//! ISST_ADDR, with a clean bit (§15.15.3), but the APM doesn't say what VMRUN and #VMEXIT do with
//! them.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::regs::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

pub spec const IA32_SPEC_CTRL: u32 = 0x48;

pub spec const STAR: u32 = 0xc000_0081;

pub spec const LSTAR: u32 = 0xc000_0082;

pub spec const CSTAR: u32 = 0xc000_0083;

pub spec const SFMASK: u32 = 0xc000_0084;

pub spec const KERNEL_GS_BASE: u32 = 0xc000_0102;

/// Whether segment register `s` is one that VMRUN and #VMEXIT switch: ES, CS, SS, or DS, with its
/// hidden state.
pub open spec fn vmrun_segment(s: SegmentReg) -> bool {
    s is Es || s is Cs || s is Ss || s is Ds
}

/// Whether VMRUN loads register `r` from the state-save area, and #VMEXIT saves it there, where the
/// exit leaves the area defined (`exit::save_defined`, and for RIP `exit::rip_defined`) (§15.5.1,
/// §15.6): RAX, RSP, RIP, RFLAGS, CR0, CR2, CR3, CR4, EFER, ES, CS, SS, DS, GDTR, IDTR, DR6, and
/// DR7; the PAT, whose guest copy is G_PAT with nested paging (§15.25.4); CR8, whose guest copy is
/// V_TPR with V_INTR_MASKING (`vintr_masking`), whereas without it CR8 reads and writes the APIC's
/// TPR (§15.21.2); and SPEC_CTRL, with SPEC_CTRL virtualization (`spec_ctrl`, Fn8000_000A_EDX[20],
/// §15.37.1), under which the guest runs with the OR of the host's and its own.
pub open spec fn vmrun_loads(vintr_masking: bool, spec_ctrl: bool, r: Reg) -> bool {
    match r {
        Reg::Gpr(n) => n == 0 || n == 4,
        Reg::Rip | Reg::Rflags | Reg::Cr0 | Reg::Cr0CacheControl | Reg::Cr2 => true,
        Reg::Cr3 | Reg::Cr4 | Reg::Dr7 | Reg::Gdtr | Reg::Idtr => true,
        Reg::Dr(n) => n == 6,
        Reg::Segment(s) => vmrun_segment(s),
        Reg::Cr8 => vintr_masking,
        Reg::Msr(index) => index == IA32_EFER || index == IA32_PAT || (spec_ctrl && index
            == IA32_SPEC_CTRL),
        _ => false,
    }
}

/// Whether #VMEXIT overwrites register `r`, so that the guest's value doesn't survive in it
/// (§15.6): RAX, RSP, RIP, RFLAGS, CR0, CR3, CR4, EFER, ES, CS, SS, DS, GDTR, and IDTR, which it
/// reloads with the host's values that VMRUN saved (§15.5.1), but for forcing CR0.PE to 1 and
/// RFLAGS.VM to 0 (§15.6; Vol. 3's VMRUN: "saved copy of CR0.PE is ignored"), as a 64-bit host
/// has them anyway; and the registers that the guest had copies of, the PAT, CR8 with
/// V_INTR_MASKING, and SPEC_CTRL with SPEC_CTRL virtualization, whose host values are in effect
/// again (§15.21.2, §15.25.2, §15.37.1). CR2 and DR6 keep the guest's values, and so does DR7, but
/// for its breakpoints, which #VMEXIT disables.
///
/// *Reading:* after #VMEXIT, a host-mode WRMSR that sets SPEC_CTRL.IBRS sets the host's copy, the
/// only one then in effect (§15.37.1). So it keeps the indirect branches that the guest made in
/// Guest mode, a less privileged prediction mode, from influencing Host mode's predictions
/// (§3.2.9). The write is needed even if the host's copy already holds IBRS: "Only indirect
/// branches that occurred prior to setting IBRS are prevented from influencing future indirect
/// branches", so "if IBRS were already set on a transition to a more privileged mode from a lesser
/// privileged mode, software at the more privileged mode must write a 1 to IBRS" (§3.2.9). The
/// exceptions, where the write is harmless but not needed, are IBRS always on
/// (Fn8000_0008_EBX[16]), where IBRS set once suffices; Same Mode IBRS (Fn8000_0008_EBX[19]),
/// under which IBRS keeps out prior indirect branches "regardless of whether the prior indirect
/// branches occurred before or after the setting of IBRS" (§3.2.9); and Automatic IBRS
/// (EFER.AIBRSE, §3.1.7), under which CPL 0 has "IBRS protection even when SPEC_CTRL[IBRS] is not
/// set".
pub open spec fn vmexit_overwrites(vintr_masking: bool, spec_ctrl: bool, r: Reg) -> bool {
    match r {
        Reg::Cr2 | Reg::Dr(_) | Reg::Dr7 => false,
        _ => vmrun_loads(vintr_masking, spec_ctrl, r),
    }
}

/// Whether VMLOAD loads register `r` from a VMCB's state-save area, and VMSAVE saves it there
/// (§15.5.2): FS, GS, TR, and LDTR, with their hidden state, whose FS and GS bases are also the
/// FS_BASE and GS_BASE MSRs; KernelGsBase, STAR, LSTAR, CSTAR, and SFMASK; and the SYSENTER MSRs.
/// #VMEXIT leaves them all as the guest had them, LDTR included (§15.6).
pub open spec fn vmload_loads(r: Reg) -> bool {
    match r {
        Reg::Segment(s) => !vmrun_segment(s),
        Reg::Msr(index) => {
            ||| index == IA32_FS_BASE || index == IA32_GS_BASE || index == KERNEL_GS_BASE
            ||| STAR <= index <= SFMASK
            ||| IA32_SYSENTER_CS <= index <= IA32_SYSENTER_EIP
        },
        _ => false,
    }
}

} // verus!
