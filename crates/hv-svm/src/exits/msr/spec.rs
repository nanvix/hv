// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the completion of an intercepted MSR access does (`msr_handled`).

use hv_hwspec::svm::efer::{efer_after_write, efer_must_flush, efer_write_faults};
use hv_virt::block::ControlBlock;
use hv_virt::exit::Exit;
use hv_virt::guest::Reg;
use hv_virt::guest::spec::Guest;
use vstd::prelude::*;

use crate::block::Block;
use crate::block::complete::completed;
use crate::exits::Handled;
use crate::filter::EFER;

verus! {

/// The backend completes, itself, an access to `msr`, a write if `write`, in block `b`: one to
/// IA32_EFER that the block's filter lets run natively.
pub open spec fn completes(b: Block, msr: u32, write: bool) -> bool {
    msr == EFER && !(b.guest().filter.msr)(msr, write)
}

/// The value that a WRMSR in guest `g` writes: EDX:EAX.
pub open spec fn edx_eax(g: Guest) -> u64 {
    ((g.reg(Reg::Gpr(2)) & 0xffff_ffff) << 32) | (g.reg(Reg::Gpr(0)) & 0xffff_ffff)
}

/// A WRMSR to IA32_EFER in guest `g` faults on a processor whose EFER bits `bits` are those of the
/// features that it supports (hv-hwspec's `svm::efer::efer_write_faults`).
pub open spec fn faults(g: Guest, bits: u64) -> bool {
    efer_write_faults(bits, g.reg(Reg::Cr0), g.reg(Reg::Efer), edx_eax(g))
}

/// Guest `g` once its RDMSR of IA32_EFER, of `len` bytes, completes: EDX:EAX holds EFER, and the
/// high halves of RAX and RDX are clear, as RDMSR leaves them in 64-bit mode (APM Vol. 3, RDMSR).
/// Outside 64-bit mode no instruction reads those halves, and the architecture leaves them
/// undefined there (SDM Vol. 1, the general-purpose registers in 64-bit mode), so clearing them is
/// one of the values that the processor may leave, as hv-vp's emulated RDMSRs leave them.
pub open spec fn read(g: Guest, len: u8) -> Guest {
    let efer = g.reg(Reg::Efer);
    completed(g.with_reg(Reg::Gpr(0), efer & 0xffff_ffff).with_reg(Reg::Gpr(2), efer >> 32), len)
}

/// Guest `g` once its WRMSR to IA32_EFER, of `len` bytes, completes without a fault: EFER holds
/// what the write leaves (hv-hwspec's `svm::efer::efer_after_write`).
pub open spec fn written(g: Guest, len: u8) -> Guest {
    completed(g.with_reg(Reg::Efer, efer_after_write(edx_eax(g))), len)
}

/// What the completion of an intercepted access to `msr`, a write if `write`, of `len` bytes,
/// does to block `old`, giving `new`, by its result `h`: the interface's MSR exit, but for an
/// access that the backend completes (`completes`). Its RDMSR completes; its WRMSR raises #GP(0)
/// where it faults for the features of the block's `efer_bits`, and completes otherwise, with a
/// fresh ASID at the next entry where it changes NXE, LMA, or LME.
pub open spec fn msr_handled(
    old: Block,
    new: Block,
    msr: u32,
    write: bool,
    len: u8,
    h: Handled,
) -> bool {
    let g = old.guest();
    if !completes(old, msr, write) {
        h == Handled::Exit(Exit::Msr { msr, write })
    } else if !write {
        h is Completed && new.guest() == read(g, len)
    } else if faults(g, old.efer_bits()) {
        h == (Handled::Raise { vector: 13, error_code: Some(0) })
    } else {
        &&& h is Completed
        &&& new.guest() == written(g, len)
        &&& efer_must_flush(g.reg(Reg::Efer), new.guest().reg(Reg::Efer))
            ==> new.asid_flush_requested()
    }
}

} // verus!
