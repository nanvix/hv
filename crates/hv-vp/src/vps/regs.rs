// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Where a VP's record holds each register that v0 knows, by its TLFS name, and the TLFS format of
//! its value (`spec::loc`, `spec::value`): the control block's registers, the record's own fields,
//! and the XSAVE area's XMM registers. A VP's view agrees with its record when each register reads
//! from the record as the view has it (`spec::agrees`).

use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;

use hv_abi_verus::register::pending_interruption as pending;
use hv_abi_verus::register::{interrupt_state, register_name as name};
use hv_hypercall::page::read_u64;
use hv_partition::partition::vp::page::read_u128;
#[cfg(verus_only)]
use hv_partition::ports::vps::TSC;
#[cfg(verus_only)]
use hv_spec::abi;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::known_register;
use hv_spec::state::Vp;
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::guest::{Reg, Segment};

use super::blocks::Blocks;
use crate::directory::Records;
use crate::record::{Record, XsaveArea};
#[cfg(verus_only)]
use spec::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Where a VP's record holds a register of v0's (`spec::loc`).
#[derive(Clone, Copy)]
pub enum Loc {
    /// CR0, which the child reads with the bits that hv owns from their shadow.
    Cr0,
    /// CR4, likewise.
    Cr4,
    /// A register of the control block's (`spec::plain`).
    Block(Reg),
    /// A segment register: its base, limit, selector, and attributes in the control block.
    Segment(Segment),
    /// GDTR if `true`, else IDTR: its base and limit in the control block.
    Table(bool),
    /// The interrupt state: the control block's interrupt shadow and NMI blocking.
    Interrupt,
    /// One of the MSRs that hv switches in software, by its index in the record's `msrs`.
    Msr(usize),
    /// An MTRR, by its index in the record's `mtrrs`.
    Mtrr(usize),
    /// An XMM register, by number, in the XSAVE area.
    Xmm(usize),
    /// The task priority.
    Cr8,
    /// XCR0.
    Xcr0,
    /// The pending interruption: the delivery that the VP's next entry makes first.
    Pending,
    /// Pending event 0.
    Event,
    /// Nowhere: a register that v0 holds at zero.
    Zero,
}

/// The segment register `k` places after ES in the TLFS order (`spec::segment_at`).
fn segment_at(k: u32) -> (s: Segment)
    ensures
        s == spec::segment_at(k as int),
{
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

/// Where a VP's record holds register `n`, by its TLFS name.
pub fn locate(n: u32) -> (l: Loc)
    ensures
        l == loc(n as nat),
        placed(l),
{
    if n == name::CR0.0 {
        Loc::Cr0
    } else if n == name::CR4.0 {
        Loc::Cr4
    } else if (name::RAX.0..=name::R15.0).contains(&n) {
        Loc::Block(Reg::Gpr((n - name::RAX.0) as u8))
    } else if n == name::RIP.0 {
        Loc::Block(Reg::Rip)
    } else if n == name::RFLAGS.0 {
        Loc::Block(Reg::Rflags)
    } else if n == name::CR2.0 {
        Loc::Block(Reg::Cr2)
    } else if n == name::CR3.0 {
        Loc::Block(Reg::Cr3)
    } else if (name::DR0.0..=name::DR3.0).contains(&n) {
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
    } else if (name::ES.0..=name::TR.0).contains(&n) {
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
    } else if (name::MTRR_PHYS_BASE0.0..=name::MTRR_PHYS_BASE0.0 + 7).contains(&n) {
        Loc::Mtrr(1 + (n - name::MTRR_PHYS_BASE0.0) as usize)
    } else if (name::MTRR_PHYS_MASK0.0..=name::MTRR_PHYS_MASK0.0 + 7).contains(&n) {
        Loc::Mtrr(9 + (n - name::MTRR_PHYS_MASK0.0) as usize)
    } else if (name::MTRR_FIX64K_00000.0..=name::MTRR_FIX64K_00000.0 + 10).contains(&n) {
        Loc::Mtrr(17 + (n - name::MTRR_FIX64K_00000.0) as usize)
    } else if (name::XMM0.0..=name::XMM0.0 + 15).contains(&n) {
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

/// The TLFS pending interruption of type `kind`, with `vector`, error code `error_code`, and
/// instruction length `insn_len` (`spec::pending_bits`).
fn pending_bits(kind: u64, vector: u8, error_code: Option<u32>, insn_len: u8) -> (v: u64)
    ensures
        v == spec::pending_bits(kind, vector, error_code, insn_len),
{
    let event = 1u64 | (kind << 1u64) | (((insn_len & 0xf) as u64) << 5u64) | ((vector as u64)
        << 16u64);
    match error_code {
        Some(code) => event | 0x10u64 | ((code as u64) << 32u64),
        None => event,
    }
}

/// The TLFS pending-interruption value of the delivery `redo` that the VP's next entry makes
/// first (`spec::interruption`).
fn pending_value(redo: Option<Injection>) -> (v: u64)
    ensures
        v == interruption(redo),
{
    match redo {
        None => 0,
        Some(Injection::Interrupt { vector }) => pending_bits(
            pending::EXTERNAL_INTERRUPT as u64,
            vector,
            None,
            0,
        ),
        Some(Injection::Nmi) => pending_bits(pending::NMI as u64, 2, None, 0),
        Some(Injection::Exception { vector, error_code }) => pending_bits(
            pending::EXCEPTION as u64,
            vector,
            error_code,
            0,
        ),
        Some(Injection::Software { vector, insn_len, exception }) => {
            let kind = if !exception {
                pending::SOFTWARE_INTERRUPT
            } else if vector == 1 {
                pending::PRIVILEGED_SOFTWARE_EXCEPTION
            } else {
                pending::SOFTWARE_EXCEPTION
            };
            pending_bits(kind as u64, vector, None, insn_len)
        },
    }
}

/// The TLFS interrupt state for the interrupt shadow `shadow` and NMI blocking `nmi`
/// (`spec::interrupt_bits`).
fn interrupt_value(shadow: bool, nmi: bool) -> (v: u64)
    ensures
        v == interrupt_bits(shadow, nmi),
{
    (if shadow {
        interrupt_state::INTERRUPT_SHADOW
    } else {
        0u64
    }) | (if nmi {
        interrupt_state::NMI_MASKED
    } else {
        0u64
    })
}

/// The value of TLFS register `n` of the VP whose record is `rec`, in the TLFS format: zero for a
/// name that v0 doesn't know or holds at zero. CR0 and CR4 read as the child reads them: the bits
/// that hv owns from their shadows (`exits::OWNED_CR0`, `exits::OWNED_CR4`).
pub fn read<B: ControlBlock, M: Records<Record<B>>>(rec: &Record<B>, n: u32) -> (v: u128)
    requires
        rec.areas::<M>(),
    ensures
        v as int == value(*rec, n as nat),
{
    match locate(n) {
        Loc::Cr0 => {
            let (cr0, _) = rec.block.cr_ownership();
            cr0.visible(rec.block.reg(Reg::Cr0)) as u128
        },
        Loc::Cr4 => {
            let (_, cr4) = rec.block.cr_ownership();
            cr4.visible(rec.block.reg(Reg::Cr4)) as u128
        },
        Loc::Block(r) => rec.block.reg(r) as u128,
        Loc::Segment(s) => {
            let base = rec.block.reg(Reg::Base(s));
            let limit = rec.block.reg(Reg::Limit(s));
            let selector = rec.block.reg(Reg::Selector(s));
            let attributes = rec.block.reg(Reg::Attributes(s));
            (base as u128) | ((limit as u128) << 64u128) | ((selector as u128) << 96u128) | ((
            attributes as u128) << 112u128)
        },
        Loc::Table(gdtr) => {
            let (base, limit) = if gdtr {
                (Reg::GdtrBase, Reg::GdtrLimit)
            } else {
                (Reg::IdtrBase, Reg::IdtrLimit)
            };
            ((rec.block.reg(limit) as u128) << 48u128) | ((rec.block.reg(base) as u128) << 64u128)
        },
        Loc::Interrupt => {
            let i = rec.block.interruptibility();
            interrupt_value(i.shadow, i.nmi_blocked) as u128
        },
        Loc::Msr(k) => rec.msrs[k] as u128,
        Loc::Mtrr(k) => rec.mtrrs[k] as u128,
        Loc::Xmm(k) => {
            let area: &XsaveArea = ptr_ref(
                M::exec_page::<XsaveArea>(rec.xsave),
                Tracked(rec.xsave_perm.borrow()),
            );
            if read_u64(area, 512) & 2 == 0 {
                0
            } else {
                read_u128(area, 160 + 16 * k)
            }
        },
        Loc::Cr8 => rec.cr8 as u128,
        Loc::Xcr0 => rec.xcr0 as u128,
        Loc::Pending => pending_value(rec.redo) as u128,
        Loc::Event => rec.event0,
        Loc::Zero => 0,
    }
}

/// The value of register `n`, which v0 knows and isn't the TSC, of VP `vp`, whose record is `rec`
/// and whose XSAVE components are `features`: its value in the view, or its reset value if the
/// view doesn't hold it.
pub fn get<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(
    rec: &Record<B>,
    features: u64,
    n: u32,
    Ghost(vp): Ghost<Vp>,
) -> (value: u128)
    requires
        agrees(vp, features, *rec),
        rec.areas::<M>(),
        known_register(n as nat),
        n != TSC,
    ensures
        value as int == if vp.regs.contains_key(n as nat) {
            vp.regs[n as nat]
        } else {
            abi::reset_value(n as nat)
        },
{
    let _ = features;
    proof {
        lemma_agrees(vp, features, *rec);
    }
    read::<B, M>(rec, n)
}

} // verus!
