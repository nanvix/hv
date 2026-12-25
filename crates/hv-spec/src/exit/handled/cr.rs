// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The effect of a child's access to a control register (`cr_effect`), as hv-vp's
//! `child::cr_access` handles the ones that exit, decoded from the exit's qualification (hv-hwspec's
//! `vmx::exit_info::cr_access`). The model's CR0 and CR4 are what the VP reads, which for the bits
//! that hv owns are their shadows, and a stage A VP's task priority is its CR8. A stage B VP's
//! accesses to CR8 are its vLAPIC's instead (`super::super::Exit::Apic`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name;
use hv_hwspec::cr::{CrState, cr0_after_mov, efer_after_mov_to_cr0, mov_to_cr0_faults};
use hv_hwspec::vmx::exit_info::cr_access;
use vstd::arithmetic::power2::pow2;

use super::{GP_VECTOR, completed, raised, redo};
use crate::abi::{field, long_mode, reg, reg_value};
use crate::exit::ExitInfo;
use crate::prim::*;

pub mod proofs;

verus! {

/// The CR4 bits that hv refuses a child: VMXE (13), SMXE (14), KL (19), CET (23), PKS (24), UINTR
/// (25), and FRED (32), the enables of features that the children's CPUID hides, which
/// `abi::registers::cr4_allowed` leaves clear (`proofs::lemma_refused_disallowed`). hv owns them
/// (hv-vp's `exits::OWNED_CR4`), with a shadow of 0, so a MOV to CR4 exits exactly when it sets
/// one of them.
pub spec const CR4_REFUSED: u64 = 0x1_0388_6000;

/// The register that general register `n` names, in the processor's encoding (0 RAX, 1 RCX, …,
/// 15 R15), as the exit's qualification reports it.
pub open spec fn gpr(n: nat) -> RegId {
    reg(register_name::RAX) + n
}

/// The value that a MOV to a control register from general register `n` writes in a VP with
/// registers `regs`: the register's low 32 bits outside 64-bit mode (`abi::long_mode`).
pub open spec fn source(regs: Regs, n: nat) -> u64 {
    let value = reg_value(regs, gpr(n)) as u64;
    if long_mode(regs) {
        value
    } else {
        value & 0xffff_ffff
    }
}

/// The state that a MOV to CR0 runs in (hv-hwspec's `cr::CrState`) for a VP with registers
/// `regs`: its CR0, CR3, CR4, and IA32_EFER; CS.L, bit 13 of CS's attributes; and whether TR holds
/// a 16-bit TSS, of type 1 or 3 in bits 3:0 of TR's attributes.
pub open spec fn cr_state(regs: Regs) -> CrState {
    let tr = field(reg_value(regs, reg(register_name::TR)) as nat, 112, 16);
    CrState {
        cr0: reg_value(regs, reg(register_name::CR0)) as u64,
        cr3: reg_value(regs, reg(register_name::CR3)) as u64,
        cr4: reg_value(regs, reg(register_name::CR4)) as u64,
        efer: reg_value(regs, reg(register_name::EFER)) as u64,
        cs_l: field(reg_value(regs, reg(register_name::CS)) as nat, 125, 2) == 1,
        tr_16bit: tr == 1 || tr == 3,
    }
}

/// Registers `regs` after a MOV of `value` to CR0, which `info` reports: #GP(0) where the processor
/// faults (hv-hwspec's `cr::mov_to_cr0_faults`); else the instruction completes, and then CR0
/// holds what the MOV writes (`cr0_after_mov`) and IA32_EFER.LMA follows the new PG
/// (`efer_after_mov_to_cr0`). RIP advances in the mode that the VP ran the MOV in, as `completed`
/// reads EFER.LMA before the write. `mov_to_cr0_faults` leaves out the loads of the
/// page-directory pointers that a MOV into 32-bit PAE paging makes: hv does what this gives, and
/// its check before every entry (hv-vp's `child::enter_planned`, `dispatch::pae_paging`) then
/// stops the run without entering the VP (`Exit::EntryRefused`), with INVALID_VP_REGISTER_VALUE, as
/// v0 doesn't run that mode (docs/abi.md).
pub open spec fn cr0_written(info: ExitInfo, regs: Regs, value: u64) -> Regs {
    let s = cr_state(regs);
    if mov_to_cr0_faults(s, value) {
        raised(regs, GP_VECTOR, Some(0))
    } else {
        completed(regs, info).insert(reg(register_name::CR0), cr0_after_mov(value) as int).insert(
            reg(register_name::EFER),
            efer_after_mov_to_cr0(s, value) as int,
        )
    }
}

/// The effect of a child's access to a control register, which `info` reports, with registers
/// `regs`:
/// - a MOV from CR8 writes the task priority, CR8, to its general register, and completes;
/// - a MOV to CR8 of a value below 16 sets CR8 and completes, and of any other value raises #GP(0)
///   (SDM Vol. 3A §11.8.6.1);
/// - a MOV to CR0 is `cr0_written`'s;
/// - a MOV to CR4 that sets a bit of `CR4_REFUSED` raises #GP(0), as on a processor without the
///   bit's feature.
///
/// A child's other accesses don't exit (hv-vp's `child::vmm::lemma_cr_host`): its CLTS and LMSW,
/// its MOVs from CR0, CR3, and CR4, its MOVs to CR3, and its MOVs to CR4 that set no bit of
/// `CR4_REFUSED`. Were one to, hv would leave it to the VMM, so they keep the registers but for the
/// delivery to redo.
#[verifier::opaque]
pub open spec fn cr_effect(info: ExitInfo, regs: Regs) -> Regs {
    let q = cr_access(field(info.qualification, 0, pow2(64)) as u64);
    let n = q.gpr as nat;
    let cr8 = reg(register_name::CR8);
    if q.kind is MovFrom && q.cr == 8 {
        completed(regs.insert(gpr(n), reg_value(regs, cr8)), info)
    } else if q.kind is MovTo {
        let value = source(regs, n);
        if q.cr == 8 {
            if value < 16 {
                completed(regs.insert(cr8, value as int), info)
            } else {
                raised(regs, GP_VECTOR, Some(0))
            }
        } else if q.cr == 0 {
            cr0_written(info, regs, value)
        } else if q.cr == 4 && value & CR4_REFUSED != 0 {
            raised(regs, GP_VECTOR, Some(0))
        } else {
            redo(regs, info)
        }
    } else {
        redo(regs, info)
    }
}

} // verus!
