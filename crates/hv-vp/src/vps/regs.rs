// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Where a VP's record holds each register that v0 knows, by its TLFS name (`spec::loc`): the
//! control block's registers, the record's own fields, and the XSAVE area's XMM registers.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_virt::guest::{Reg, Segment};

#[cfg(verus_only)]
use spec::*;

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

} // verus!
