// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The completion of the intercepted MSR accesses (V8c; docs/architecture/svm-control-blocks.md,
//! "Control blocks", EFER.SVME and the intercept filter). The MSRPM intercepts the accesses that
//! the policy intercepts, every access to its third range (C001_0000h to C001_1FFFh), which a
//! filter can't let run natively, every access to IA32_EFER, whatever the policy says, to keep
//! EFER.SVME set, and every write to IA32_DEBUGCTL, which the trampoline switches, taking back only
//! the clear of BTF that a #DB makes. Each is the interface's MSR exit, which hv's handlers take as
//! on VMX, but an access to IA32_EFER or a write to IA32_DEBUGCTL that the policy lets run
//! natively: the backend completes it itself, as VMX would have run it, against the guest's own
//! EFER (`Reg::Efer`), whose SVME bit is clear, since hv hides SVM from every guest, or into the
//! guest's own IA32_DEBUGCTL.
//!
//! RDMSR returns the guest's EFER in EDX:EAX. WRMSR raises #GP(0) where a processor with the VP's
//! features would (hv-hwspec's `svm::efer::efer_write_faults` of the block's `efer_bits`, which
//! leave SVME out), and writes EFER otherwise, as `svm::efer::efer_after_write` says. Where the
//! write changes NXE, LMA, or LME, the block's next entry uses a fresh ASID, since VMRUN doesn't
//! flush the guest's translations for them (`svm::efer::efer_must_flush`). RDMSR and WRMSR raise
//! #GP above CPL 0 before their intercepts, so only the guest's kernel reaches this code.
//!
//! A WRMSR to IA32_DEBUGCTL raises #GP(0) for a value that sets a bit but BTF, which no block holds,
//! since none virtualizes the LBR records (`block::entry::spec::holds`); the root's handlers do the
//! same. A value that would give a child's VP a bit that it lacks puts back the state from before
//! the entry and reports an unsupported exit, as VMX's check of the exit's state does for a child's
//! native write, since a child's run gains no bit of the MSR (hv-virt's `Processor::enter`). The
//! WRMSR retires first, so a single step's trap after it depends on BTF as it was.

use hv_virt::block::ControlBlock;
use hv_virt::exit::Exit;
use hv_virt::guest::Reg;
use vstd::prelude::*;

use super::Handled;
#[cfg(verus_keep_ghost)]
use super::spec::handled;
use crate::bits::bit;
use crate::block::{Block, DEBUGCTL_BTF};
use crate::filter::{DEBUGCTL, EFER};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Completes or reports an intercepted RDMSR, or a WRMSR if `write`, of MSR `msr`, which the
/// guest's code gave `len` bytes (`spec::msr_handled`): the interface's MSR exit, but for an
/// access to IA32_EFER or a write to IA32_DEBUGCTL that the block's filter lets run natively,
/// which it completes or refuses.
pub fn complete(block: &mut Block, msr: u32, write: bool, len: u8) -> (h: Handled)
    requires
        old(block).guest().injection is None,
    ensures
        handled(*old(block), *final(block), h),
        spec::msr_handled(*old(block), *final(block), msr, write, len, h),
{
    if !(msr == EFER || (msr == DEBUGCTL && write)) || block.msr_exits(msr, write) {
        Handled::Exit(Exit::Msr { msr, write })
    } else if msr == DEBUGCTL {
        write_debugctl(block, len)
    } else if write {
        write_efer(block, len)
    } else {
        read_efer(block, len);
        Handled::Completed
    }
}

/// Completes the guest's RDMSR of IA32_EFER, of `len` bytes (`spec::read`).
fn read_efer(block: &mut Block, len: u8)
    requires
        old(block).guest().injection is None,
    ensures
        handled(*old(block), *final(block), Handled::Completed),
        final(block).guest() == spec::read(old(block).guest(), len),
{
    let efer = block.reg(Reg::Efer);
    block.set_reg(Reg::Gpr(0), efer & 0xffff_ffff);
    block.set_reg(Reg::Gpr(2), efer >> 32);
    block.complete_insn(len);
    proof {
        proofs::lemma_read_runs(old(block).guest(), len);
    }
}

/// Completes the guest's WRMSR to IA32_EFER, of `len` bytes, or reports the #GP(0) that it raises
/// (`spec::msr_handled`).
fn write_efer(block: &mut Block, len: u8) -> (h: Handled)
    requires
        old(block).guest().injection is None,
        spec::completes(*old(block), EFER, true),
    ensures
        handled(*old(block), *final(block), h),
        spec::msr_handled(*old(block), *final(block), EFER, true, len, h),
{
    let (efer, cr0) = (block.reg(Reg::Efer), block.reg(Reg::Cr0));
    let (rax, rdx) = (block.reg(Reg::Gpr(0)), block.reg(Reg::Gpr(2)));
    let value = ((rdx & 0xffff_ffff) << 32) | (rax & 0xffff_ffff);
    if faults(block.efer_bits(), cr0, efer, value) {
        return Handled::Raise { vector: 13, error_code: Some(0) };
    }
    let new = value & !0xfeu64;
    block.set_reg(Reg::Efer, new);
    block.complete_insn(len);
    proof {
        assert(block.guest().reg(Reg::Efer) == new);
    }
    if (efer ^ new) & (0x800 | 0x400 | 0x100) != 0 {
        block.flush_asid_on_entry();
    }
    proof {
        proofs::lemma_written_runs(old(block).guest(), len);
    }
    Handled::Completed
}

/// Completes the guest's WRMSR to IA32_DEBUGCTL, of `len` bytes, or refuses it
/// (`spec::msr_handled`): #GP(0) for a value with a bit but BTF, and an unsupported exit for one
/// that gives a child's VP a bit that it lacks.
fn write_debugctl(block: &mut Block, len: u8) -> (h: Handled)
    requires
        old(block).guest().injection is None,
        spec::completes(*old(block), DEBUGCTL, true),
    ensures
        handled(*old(block), *final(block), h),
        spec::msr_handled(*old(block), *final(block), DEBUGCTL, true, len, h),
{
    let (rax, rdx) = (block.reg(Reg::Gpr(0)), block.reg(Reg::Gpr(2)));
    let value = ((rdx & 0xffff_ffff) << 32) | (rax & 0xffff_ffff);
    if value & !DEBUGCTL_BTF != 0 {
        return Handled::Raise { vector: 13, error_code: Some(0) };
    }
    if block.child() && value & !block.reg(Reg::DebugCtl) != 0 {
        return Handled::Unsupported;
    }
    block.complete_insn(len);
    block.set_reg(Reg::DebugCtl, value);
    proof {
        proofs::lemma_debugctl_written_runs(old(block).guest(), len);
    }
    Handled::Completed
}

/// Whether a WRMSR of `value` to EFER, which holds `efer`, faults where CR0 is `cr0` and EFER's
/// bits `bits` are those of the supported features (hv-hwspec's `svm::efer::efer_write_faults`):
/// it sets a reserved bit (FFFF_FFFF_FEC9_02FEh) but the RAZ bits 7:1, or another bit outside
/// `bits`, changes LMA (bit 10), or changes LME (bit 8) while CR0.PG is set.
fn faults(bits: u64, cr0: u64, efer: u64, value: u64) -> (r: bool)
    ensures
        r == hv_hwspec::svm::efer::efer_write_faults(bits, cr0, efer, value),
{
    proof {
        hv_hwspec::svm::caps::proofs::lemma_reserved_masks();
    }
    let allowed = (bits & !0xffff_ffff_fec9_02feu64) | 0xfe;
    let (lma, lme, paging) = (0x400u64, 0x100u64, bit(cr0, 31));
    value & !allowed != 0 || value & lma != efer & lma || value & lme != efer & lme && paging
}

} // verus!
