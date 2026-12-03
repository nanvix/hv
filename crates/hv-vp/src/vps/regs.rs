// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Where a VP's record holds each register that v0 knows, by its TLFS name, and the TLFS format of
//! its value: the control block's registers, the record's own fields, and the XSAVE area's XMM
//! registers.

use vstd::prelude::*;
use vstd::raw_ptr::{ptr_mut_ref, ptr_ref};

use hv_abi_verus::register::pending_interruption as pending;
use hv_abi_verus::register::{interrupt_state, register_name as name};
use hv_partition::root::cr::{CR0_NE, CR4_VMXE};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::guest::{CHILD_CR0, Owned, Reg, Segment};

use crate::directory::Records;
use crate::exits::{OWNED_CR0, OWNED_CR4};
use crate::record::{Record, XsaveArea};

verus! {

/// The segment registers in TLFS order, from ES.
const SEGMENTS: [Segment; 8] = [
    Segment::Es,
    Segment::Cs,
    Segment::Ss,
    Segment::Ds,
    Segment::Fs,
    Segment::Gs,
    Segment::Ldtr,
    Segment::Tr,
];

/// The control block's register that holds TLFS register `n`, if it's one of them, with
/// `name::RSP` and the other general registers by number.
#[verifier::external_body]
fn block_reg(n: u32) -> Option<Reg> {
    if (name::RAX.0..=name::R15.0).contains(&n) {
        Some(Reg::Gpr((n - name::RAX.0) as u8))
    } else if n == name::RIP.0 {
        Some(Reg::Rip)
    } else if n == name::RFLAGS.0 {
        Some(Reg::Rflags)
    } else if n == name::CR0.0 {
        Some(Reg::Cr0)
    } else if n == name::CR2.0 {
        Some(Reg::Cr2)
    } else if n == name::CR3.0 {
        Some(Reg::Cr3)
    } else if n == name::CR4.0 {
        Some(Reg::Cr4)
    } else if (name::DR0.0..=name::DR3.0).contains(&n) {
        Some(Reg::Dr((n - name::DR0.0) as u8))
    } else if n == name::DR6.0 {
        Some(Reg::Dr6)
    } else if n == name::DR7.0 {
        Some(Reg::Dr7)
    } else if n == name::EFER.0 {
        Some(Reg::Efer)
    } else if n == name::PAT.0 {
        Some(Reg::Pat)
    } else if n == name::SYSENTER_CS.0 {
        Some(Reg::SysenterCs)
    } else if n == name::SYSENTER_EIP.0 {
        Some(Reg::SysenterEip)
    } else if n == name::SYSENTER_ESP.0 {
        Some(Reg::SysenterEsp)
    } else {
        None
    }
}

/// The index in the record's `msrs` (`switch::SWITCHED_MSRS`' order) of TLFS register `n`, if it's
/// one of them.
#[verifier::external_body]
fn msr_index(n: u32) -> Option<usize> {
    if n == name::STAR.0 {
        Some(0)
    } else if n == name::LSTAR.0 {
        Some(1)
    } else if n == name::CSTAR.0 {
        Some(2)
    } else if n == name::SFMASK.0 {
        Some(3)
    } else if n == name::KERNEL_GS_BASE.0 {
        Some(4)
    } else if n == name::TSC_AUX.0 {
        Some(5)
    } else if n == name::XSS.0 {
        Some(6)
    } else {
        None
    }
}

/// The index in the record's `mtrrs` of TLFS register `n`, if it's an MTRR.
#[verifier::external_body]
fn mtrr_index(n: u32) -> Option<usize> {
    if n == name::MTRR_DEF_TYPE.0 {
        Some(0)
    } else if (name::MTRR_PHYS_BASE0.0..name::MTRR_PHYS_BASE0.0 + 8).contains(&n) {
        Some(1 + (n - name::MTRR_PHYS_BASE0.0) as usize)
    } else if (name::MTRR_PHYS_MASK0.0..name::MTRR_PHYS_MASK0.0 + 8).contains(&n) {
        Some(9 + (n - name::MTRR_PHYS_MASK0.0) as usize)
    } else if (name::MTRR_FIX64K_00000.0..=name::MTRR_FIX64K_00000.0 + 10).contains(&n) {
        Some(17 + (n - name::MTRR_FIX64K_00000.0) as usize)
    } else {
        None
    }
}

/// A segment register's TLFS value: its base, limit, selector, and attributes.
#[verifier::external_body]
fn segment_value<B: ControlBlock>(block: &B, s: Segment) -> u128 {
    let base = block.reg(Reg::Base(s)) as u128;
    let limit = block.reg(Reg::Limit(s)) as u128;
    let selector = block.reg(Reg::Selector(s)) as u128;
    let attributes = block.reg(Reg::Attributes(s)) as u128;
    base | (limit << 64) | (selector << 96) | (attributes << 112)
}

/// The TLFS pending-interruption value of the delivery `redo` that the VP's next entry makes first.
#[verifier::external_body]
fn pending_value(redo: Option<Injection>) -> u128 {
    let (kind, vector, error_code) = match redo {
        None => return 0,
        Some(Injection::Interrupt { vector }) => (pending::EXTERNAL_INTERRUPT, vector, None),
        Some(Injection::Nmi) => (pending::NMI, 2, None),
        Some(Injection::Exception { vector, error_code }) => (
            pending::EXCEPTION,
            vector,
            error_code,
        ),
        Some(Injection::Software { vector, exception, .. }) => {
            let kind = if exception {
                pending::SOFTWARE_EXCEPTION
            } else {
                pending::SOFTWARE_INTERRUPT
            };
            (kind, vector, None)
        },
    };
    let mut v = pending::PENDING | ((kind as u64) << pending::TYPE_SHIFT) | ((vector as u64)
        << pending::VECTOR_SHIFT);
    if let Some(code) = error_code {
        v |= pending::DELIVER_ERROR_CODE | ((code as u64) << pending::ERROR_CODE_SHIFT);
    }
    v as u128
}

/// The delivery that TLFS pending-interruption value `v` asks for, which `register_value_valid`
/// allows.
#[verifier::external_body]
fn pending_of(v: u64) -> Option<Injection> {
    if v & pending::PENDING == 0 {
        return None;
    }
    let kind = ((v >> pending::TYPE_SHIFT) & 7) as u8;
    let vector = (v >> pending::VECTOR_SHIFT) as u8;
    let error_code = if v & pending::DELIVER_ERROR_CODE != 0 {
        Some((v >> pending::ERROR_CODE_SHIFT) as u32)
    } else {
        None
    };
    if kind == pending::EXTERNAL_INTERRUPT {
        Some(Injection::Interrupt { vector })
    } else if kind == pending::NMI {
        Some(Injection::Nmi)
    } else if kind == pending::EXCEPTION {
        Some(Injection::Exception { vector, error_code })
    } else {
        Some(
            Injection::Software {
                vector,
                insn_len: 0,
                exception: kind != pending::SOFTWARE_INTERRUPT,
            },
        )
    }
}

/// The value of TLFS register `n`, one that v0 knows but the TSC, of the VP whose record is
/// `rec`, in the TLFS format. CR0 and CR4 read as the child reads them: the bits that hv owns from
/// their shadows (`exits::OWNED_CR0`, `exits::OWNED_CR4`).
#[verifier::external_body]
pub fn read<B: ControlBlock, M: Records<Record<B>>>(rec: &Record<B>, n: u32) -> u128 {
    if n == name::CR0.0 || n == name::CR4.0 {
        let (cr0, cr4) = rec.block.cr_ownership();
        let visible = if n == name::CR0.0 {
            cr0.visible(rec.block.reg(Reg::Cr0))
        } else {
            cr4.visible(rec.block.reg(Reg::Cr4))
        };
        return visible as u128;
    }
    if let Some(r) = block_reg(n) {
        return rec.block.reg(r) as u128;
    }
    if let Some(k) = msr_index(n) {
        return rec.msrs[k] as u128;
    }
    if let Some(k) = mtrr_index(n) {
        return rec.mtrrs[k] as u128;
    }
    if (name::ES.0..=name::TR.0).contains(&n) {
        return segment_value(&rec.block, SEGMENTS[(n - name::ES.0) as usize]);
    }
    if n == name::IDTR.0 || n == name::GDTR.0 {
        let (base, limit) = if n == name::IDTR.0 {
            (Reg::IdtrBase, Reg::IdtrLimit)
        } else {
            (Reg::GdtrBase, Reg::GdtrLimit)
        };
        return ((rec.block.reg(limit) as u128) << 48) | ((rec.block.reg(base) as u128) << 64);
    }
    if (name::XMM0.0..name::XMM0.0 + 16).contains(&n) {
        let area: &XsaveArea = ptr_ref(
            M::exec_page::<XsaveArea>(rec.xsave),
            Tracked(rec.xsave_perm.borrow()),
        );
        if area[512] & 2 == 0 {
            return 0;
        }
        let off = 160 + 16 * (n - name::XMM0.0) as usize;
        let mut v: u128 = 0;
        let mut k: usize = 16;
        while k > 0 {
            k -= 1;
            v = (v << 8) | area[off + k] as u128;
        }
        return v;
    }
    if n == name::CR8.0 {
        return rec.cr8 as u128;
    }
    if n == name::XFEM.0 {
        return rec.xcr0 as u128;
    }
    if n == name::PENDING_INTERRUPTION.0 {
        return pending_value(rec.redo);
    }
    if n == name::INTERRUPT_STATE.0 {
        let i = rec.block.interruptibility();
        let shadow = if i.shadow {
            interrupt_state::INTERRUPT_SHADOW
        } else {
            0
        };
        let nmi = if i.nmi_blocked {
            interrupt_state::NMI_MASKED
        } else {
            0
        };
        return (shadow | nmi) as u128;
    }
    0
}

/// Sets TLFS register `n`, one that v0 knows but the TSC, of the VP whose record is `rec`, to
/// `value`, in the TLFS format, which the register may hold. The bits of CR0 and CR4 that hv owns
/// go to their shadows, as a child's own MOV to CR0 does (`exits::mov_to_cr0`): the child runs
/// with CD and NW clear and NE set, and with none of CR4's owned bits but VMXE, which VMX needs.
#[verifier::external_body]
pub fn write<B: ControlBlock, M: Records<Record<B>>>(rec: &mut Record<B>, n: u32, value: u128) {
    if n == name::CR0.0 {
        let v = value as u64;
        let (_, cr4) = rec.block.cr_ownership();
        rec.block.set_reg(Reg::Cr0, (v & !CHILD_CR0) | CR0_NE);
        rec.block.set_cr_ownership(Owned { mask: OWNED_CR0, shadow: v & OWNED_CR0 }, cr4);
    } else if n == name::CR4.0 {
        let v = value as u64;
        let (cr0, _) = rec.block.cr_ownership();
        rec.block.set_reg(Reg::Cr4, (v & !OWNED_CR4) | CR4_VMXE);
        rec.block.set_cr_ownership(cr0, Owned { mask: OWNED_CR4, shadow: 0 });
    } else if let Some(r) = block_reg(n) {
        rec.block.set_reg(r, value as u64);
    } else if let Some(k) = msr_index(n) {
        rec.msrs[k] = value as u64;
    } else if let Some(k) = mtrr_index(n) {
        rec.mtrrs[k] = value as u64;
    } else if (name::ES.0..=name::TR.0).contains(&n) {
        let s = SEGMENTS[(n - name::ES.0) as usize];
        rec.block.set_reg(Reg::Base(s), value as u64);
        rec.block.set_reg(Reg::Limit(s), (value >> 64) as u32 as u64);
        rec.block.set_reg(Reg::Selector(s), (value >> 96) as u16 as u64);
        rec.block.set_reg(Reg::Attributes(s), (value >> 112) as u16 as u64);
    } else if n == name::IDTR.0 || n == name::GDTR.0 {
        let (base, limit) = if n == name::IDTR.0 {
            (Reg::IdtrBase, Reg::IdtrLimit)
        } else {
            (Reg::GdtrBase, Reg::GdtrLimit)
        };
        rec.block.set_reg(limit, (value >> 48) as u16 as u64);
        rec.block.set_reg(base, (value >> 64) as u64);
    } else if (name::XMM0.0..name::XMM0.0 + 16).contains(&n) {
        let area: &mut XsaveArea = ptr_mut_ref(
            M::exec_page::<XsaveArea>(rec.xsave),
            Tracked(rec.xsave_perm.borrow_mut()),
        );
        if area[512] & 2 == 0 {
            let mut k: usize = 160;
            while k < 416 {
                area[k] = 0;
                k += 1;
            }
            area[512] |= 2;
        }
        let off = 160 + 16 * (n - name::XMM0.0) as usize;
        let mut k: usize = 0;
        while k < 16 {
            area[off + k] = (value >> (8 * k as u32)) as u8;
            k += 1;
        }
    } else if n == name::CR8.0 {
        rec.cr8 = value as u8;
    } else if n == name::XFEM.0 {
        rec.xcr0 = value as u64;
    } else if n == name::PENDING_INTERRUPTION.0 {
        rec.redo = pending_of(value as u64);
    } else if n == name::INTERRUPT_STATE.0 {
        let v = value as u64;
        rec.block.set_blocking(
            v & interrupt_state::INTERRUPT_SHADOW != 0,
            v & interrupt_state::NMI_MASKED != 0,
        );
    }
}

} // verus!
