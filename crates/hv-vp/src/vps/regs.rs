// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Where a VP's record holds each register that v0 knows, by its TLFS name, and the TLFS format of
//! its value (`spec::loc`): the control block's registers, the record's own fields, and the XSAVE
//! area's XMM registers.

use vstd::prelude::*;

use hv_virt::guest::{Reg, Segment};

#[cfg(verus_keep_ghost)]
pub mod spec;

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

} // verus!
