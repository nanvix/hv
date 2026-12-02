// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! One execution of the root's VMCALL (docs/abi.md, "Calling convention"): the privilege check,
//! the decoding, the call, and how hv returns to the root.
//!
//! The root exit loop hands the dispatcher the root's VMCALL registers and applies the [`Return`].
//! The dispatcher checks the control word and the pages, copies the input page once into hv's
//! buffer, and decodes and acts only on that copy; it writes the output once, at the end.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// The root's registers that its VMCALL passes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VmcallRegs {
    pub rcx: u64,
    pub rdx: u64,
    pub r8: u64,
    /// SS's attributes, as VMX's access rights and the TLFS's segment attributes lay them out:
    /// the DPL, which is the CPL, is in bits 6:5.
    pub ss_attributes: u16,
}

/// How hv returns to the root from its VMCALL.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Return {
    /// Injects #UD, with RIP still at the VMCALL: the root's user mode called hv.
    Ud,
    /// The call completed: RAX gets `rax`, RDX and R8 a fast call's outputs, and RIP moves past
    /// the VMCALL.
    Complete { rax: u64, fast_out: Option<(u64, u64)> },
    /// The rep call continues: RCX gets the control word with the new rep start index, and RIP
    /// stays at the VMCALL.
    Continue { rcx: u64 },
    /// DispatchVp, which the world switch runs and completes.
    DispatchVp { partition: u64, vp: u64 },
}

} // verus!
