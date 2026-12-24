// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The completion of the intercepted control-register accesses (V8b; docs/architecture/
//! svm-control-blocks.md, "Control blocks", CR0 and CR4 ownership). SVM has no read shadows or
//! guest/host masks, so a block that owns bits of CR0 or CR4 intercepts the register's writes, and
//! its reads while an owned bit's shadow differs from the register. hv completes, itself, exactly
//! the accesses that hv-virt's interface says don't exit (`spec::write_exits`, `lmsw_exits`, and
//! `clts_exits`): reads, which see the shadow's bits where hv owns them, and writes that leave
//! every owned bit as its shadow has it. Every other access to CR0 or CR4, and every access to
//! another control register, is the interface's CR-access exit (`proofs::lemma_exits`), and one
//! that hv-virt's interface allows (`Guest::cr_exit_ok`, `proofs::lemma_cr_exit_ok`), but for an
//! access to CR0 outside CPL 0 (`Guest::cpl0`), where the processor faults before the intercept
//! (APM Vol. 2 Table 15-7), which hv refuses.
//!
//! A completed write does what the processor would have done, by hv-hwspec's model of a guest's
//! CR0 and CR4 writes under SVM (`svm::cr`), against the VMCB's registers, which the processor
//! checked before the intercept (APM Vol. 2 Table 15-7). hv refuses a write whose outcome the APM
//! leaves open, or on which the processor should already have faulted, and one whose register
//! value, with hv's bits in it, the model wouldn't take either (`spec::access`). CR0 takes ET,
//! EFER.LMA follows PG under LME, and the VP gets a fresh ASID where the write would flush its TLB
//! natively, or where §15.16 makes a VMM that changes the register flush; LMSW and CLTS never need
//! one (`proofs::lemma_low_cr0_writes`). No access reads the PDPTEs: under SVM, the processor
//! checks them as it translates.

use hv_hwspec::insn::{Insn, Mode};
use hv_hwspec::svm::caps::SvmCaps;
use hv_virt::block::ControlBlock;
use hv_virt::exit::{CrOp, Exit};
use hv_virt::guest::{Owned, Reg, Segment};
use vstd::prelude::*;

use super::Handled;
#[cfg(verus_keep_ghost)]
use super::spec::handled;
use crate::block::Block;
#[cfg(verus_keep_ghost)]
use crate::block::complete::{completed, lemma_completed_runs};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Completes or reports an intercepted access to a control register, `insn`: a MOV to or from
/// CR0, CR4, or CR8, CLTS, LMSW from a register, or SMSW into one, which the guest's code gave
/// `len` bytes and operand size `size` (SMSW's), on a processor with capabilities `caps`, as
/// `access` decides it from the block (`spec::cr_handled`, which says what it wrote). A LOCK that
/// the instruction can't take never reaches it: the exit layer raises the #UD first.
#[verifier::spinoff_prover]
pub fn complete(block: &mut Block, caps: &SvmCaps, insn: Insn, len: u8, size: u8) -> (h: Handled)
    requires
        old(block).guest().injection is None,
        insn is MovToCr || insn is MovFromCr || insn is Clts || insn is Lmsw || insn is Smsw,
    ensures
        handled(*old(block), *final(block), h),
        h matches Handled::Exit(e) ==> old(block).guest().cr_exit_ok(e),
        spec::cr_handled(*caps, *old(block), *final(block), insn, len, size, h),
{
    let n = match insn {
        Insn::MovToCr { gpr, .. } => gpr,
        Insn::MovFromCr { gpr, .. } => gpr,
        Insn::Lmsw { gpr } => gpr,
        Insn::Smsw { gpr } => gpr,
        _ => 0,
    };
    // The decoder names registers 0 to 15; anything else is refused rather than guessed.
    if n >= 16 {
        return Handled::Unsupported;
    }
    let gpr = block.reg(Reg::Gpr(n));
    let owned = block.cr_ownership();
    let tr = block.reg(Reg::Attributes(Segment::Tr)) & 0xf;
    let r = Regs {
        cr0: block.reg(Reg::Cr0),
        cr3: block.reg(Reg::Cr3),
        cr4: block.reg(Reg::Cr4),
        efer: block.reg(Reg::Efer),
        cs_l: block.reg(Reg::Attributes(Segment::Cs)) & 0x2000 != 0,
        tr_16bit: tr == 1 || tr == 3,
    };
    let mode = block.mode();
    let ghost g = block.guest();
    proof {
        assert(r == spec::regs(g) && n == spec::operand(insn));
        proofs::lemma_writes_keep_owned(*caps, r, owned, mode, insn, gpr, size);
    }
    match access(caps, &r, owned, mode, insn, gpr, size) {
        Access::Exit(e) => {
            // An access to CR0 exits only at CPL 0 (`Guest::cr_exit_ok`): the processor checks
            // the CPL before the intercepts, so hv refuses one that reports another.
            let cr0 = match e {
                Exit::CrAccess { cr, .. } => cr == 0,
                _ => false,
            };
            if cr0 && !cpl0(block) {
                return Handled::Unsupported;
            }
            proof {
                proofs::lemma_cr_exit_ok(*caps, r, g, insn, n, size);
            }
            Handled::Exit(e)
        },
        Access::Refused => Handled::Unsupported,
        // A completion retires the instruction first, in the code mode that it ran in: a write
        // that leaves long mode changes the width that `complete_insn` wraps RIP at.
        Access::Read { gpr: d, value } => {
            block.complete_insn(len);
            proof {
                // NMIs stay as blocked as they were (`handled`), said before the registers change.
                assert(block.guest().nmi_blocked == g.nmi_blocked);
            }
            block.set_reg(Reg::Gpr(d), value);
            proof {
                lemma_completed_runs(g, len);
                proofs::lemma_ran_trans(g, completed(g, len), block.guest());
            }
            Handled::Completed
        },
        Access::Write { cr0: c0, cr4: c4, efer, flush } => {
            block.complete_insn(len);
            proof {
                assert(block.guest().nmi_blocked == g.nmi_blocked);
            }
            block.set_reg(Reg::Cr0, c0);
            block.set_reg(Reg::Cr4, c4);
            block.set_reg(Reg::Efer, efer);
            if flush {
                block.flush_asid_on_entry();
            }
            proof {
                let done = completed(g, len);
                assert(done.reg(Reg::Cr0) == g.reg(Reg::Cr0) && done.reg(Reg::Cr4) == g.reg(
                    Reg::Cr4,
                ));
                lemma_completed_runs(g, len);
                proofs::lemma_ran_trans(g, done, block.guest());
            }
            Handled::Completed
        },
    }
}

/// Whether `block`'s guest runs at CPL 0, outside virtual-8086 mode (`Guest::cpl0`): SS's DPL is
/// the VMCB's CPL field.
fn cpl0(block: &Block) -> (r: bool)
    ensures
        r == block.guest().cpl0(),
{
    block.reg(Reg::Attributes(Segment::Ss)) & 0x60 == 0 && block.reg(Reg::Rflags) & 0x2_0000 == 0
}

/// The VMCB's registers that completing an access to CR0 or CR4 reads.
#[derive(Clone, Copy, Debug)]
pub struct Regs {
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub efer: u64,
    /// CS.L.
    pub cs_l: bool,
    /// Whether TR holds a 16-bit TSS (type 1 or 3).
    pub tr_16bit: bool,
}

/// What hv does with a guest's intercepted access to a control register (`access`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    /// The access exits to hv's handlers, as the interface's CR access, with the guest's state as
    /// it was.
    Exit(Exit),
    /// hv completes a read: general register `gpr` gets `value`.
    Read { gpr: u8, value: u64 },
    /// hv completes a write: the VMCB's CR0, CR4, and EFER after it, and whether the VP needs a
    /// fresh ASID.
    Write { cr0: u64, cr4: u64, efer: u64, flush: bool },
    /// hv refuses the access, as unsupported.
    Refused,
}

/// What hv does with a guest's access `insn` to a control register (`spec::access`), with the
/// VMCB's registers `r`, the processor's capabilities `caps`, hv's ownership `owned` of CR0's and
/// CR4's bits, in code `mode`. `gpr` is the value of the general register that `insn` names, and
/// `size` the instruction's operand size (`insn::operand_size`), which only SMSW's result depends
/// on.
pub fn access(
    caps: &SvmCaps,
    r: &Regs,
    owned: (Owned, Owned),
    mode: Mode,
    insn: Insn,
    gpr: u64,
    size: u8,
) -> (a: Access)
    ensures
        a == spec::access(*caps, *r, owned, mode, insn, gpr, size),
{
    let (cr0, cr4) = owned;
    match insn {
        Insn::MovFromCr { cr, gpr: n } => {
            if cr == 0 {
                Access::Read { gpr: n, value: moved(mode, cr0.visible(r.cr0)) }
            } else if cr == 4 {
                Access::Read { gpr: n, value: moved(mode, cr4.visible(r.cr4)) }
            } else {
                Access::Exit(Exit::CrAccess { cr, op: CrOp::Read { gpr: n } })
            }
        },
        Insn::MovToCr { cr, gpr: n } => {
            let value = moved(mode, gpr);
            if cr == 0 && !write_exits(cr0, value) {
                cr0_write(r, cr0, value)
            } else if cr == 4 && !write_exits(cr4, value) {
                cr4_write(caps, r, cr4, value)
            } else {
                Access::Exit(Exit::CrAccess { cr, op: CrOp::Write { gpr: n } })
            }
        },
        Insn::Clts => {
            if cr0.mask & 8 != 0 && cr0.shadow & 8 != 0 {
                Access::Exit(Exit::CrAccess { cr: 0, op: CrOp::Clts })
            } else {
                let new = written(cr0, r.cr0, cr0.visible(r.cr0) & !0x8u64);
                Access::Write { cr0: new, cr4: r.cr4, efer: r.efer, flush: flush(r, new, r.cr4) }
            }
        },
        Insn::Lmsw { .. } => {
            let source = gpr as u16;
            if lmsw_exits(cr0, source) {
                Access::Exit(Exit::CrAccess { cr: 0, op: CrOp::Lmsw { source } })
            } else {
                let view = cr0.visible(r.cr0);
                let new = written(
                    cr0,
                    r.cr0,
                    (view & !0xfu64) | (source as u64 & 0xf) | (view & 1),
                );
                Access::Write { cr0: new, cr4: r.cr4, efer: r.efer, flush: flush(r, new, r.cr4) }
            }
        },
        Insn::Smsw { gpr: n } => {
            let view = cr0.visible(r.cr0);
            let value = if size == 64 {
                view
            } else if size == 32 {
                view & 0xffff_ffff
            } else {
                (gpr & !0xffffu64) | (view & 0xffff)
            };
            Access::Read { gpr: n, value }
        },
        _ => Access::Refused,
    }
}

/// What MOV to or from a control register moves from `v` in code `mode` (`insn::cr_moved`).
fn moved(mode: Mode, v: u64) -> (r: u64)
    ensures
        r == hv_hwspec::insn::cr_moved(mode, v),
{
    match mode {
        Mode::Long => v,
        Mode::Legacy { .. } => v & 0xffff_ffff,
    }
}

/// Whether the guest's MOV of `value` to a register of which hv owns bits `owned` exits
/// (`spec::write_exits`).
fn write_exits(owned: Owned, value: u64) -> (r: bool)
    ensures
        r == spec::write_exits(owned, value),
{
    (value ^ owned.shadow) & owned.mask != 0
}

/// Whether the guest's LMSW of `source` exits, with hv's ownership `owned` of CR0's bits
/// (`spec::lmsw_exits`).
fn lmsw_exits(owned: Owned, source: u16) -> (r: bool)
    ensures
        r == spec::lmsw_exits(owned, source),
{
    let v = source as u64;
    owned.mask & 1 != 0 && v & 1 != 0 && owned.shadow & 1 == 0 || (v ^ owned.shadow) & owned.mask
        & 0xe != 0
}

/// The register value that hv writes for the guest's new view `view` of a register whose value
/// is `actual` (`spec::written`).
fn written(owned: Owned, actual: u64, view: u64) -> (r: u64)
    ensures
        r == spec::written(owned, actual, view),
{
    (view & !owned.mask) | (actual & owned.mask)
}

/// Whether the processor would take a MOV of `value` to CR0 without fault, as the APM decides it,
/// from the VMCB's registers `r` (`svm::cr::mov_to_cr0_faults` is `Some(false)`).
fn cr0_ok(r: &Regs, value: u64) -> (ok: bool)
    ensures
        ok == (hv_hwspec::svm::cr::mov_to_cr0_faults(spec::state(*r), value) == Some(false)),
{
    let activates = r.efer & (1u64 << 8u64) != 0 && r.cr0 & (1u64 << 31u64) == 0 && value & (1u64
        << 31u64) != 0;
    let faults = value >> 32u64 != 0 || value & (1u64 << 31u64) != 0 && value & (1u64 << 0u64) == 0
        || value & (1u64 << 29u64) != 0 && value & (1u64 << 30u64) == 0 || activates && (r.cr4 & (
    1u64 << 5u64) == 0 || r.cs_l) || value & (1u64 << 31u64) == 0 && r.cr4 & (1u64 << 17u64) != 0
        || value & (1u64 << 16u64) == 0 && r.cr4 & (1u64 << 23u64) != 0;
    let open = value & !0xe005_003fu64 != 0 || activates && r.tr_16bit || value & (1u64 << 31u64)
        == 0 && r.efer & (1u64 << 10u64) != 0 && r.cs_l;
    !faults && !open
}

/// Whether the processor would take a MOV of `value` to CR4 without fault, as the APM decides it,
/// from the VMCB's registers `r` (`svm::cr::mov_to_cr4_faults` is `Some(false)`).
fn cr4_ok(caps: &SvmCaps, r: &Regs, value: u64) -> (ok: bool)
    ensures
        ok == (hv_hwspec::svm::cr::mov_to_cr4_faults(*caps, spec::state(*r), value) == Some(false)),
{
    let ia32e = r.efer & (1u64 << 10u64) != 0;
    let faults = value & !caps.cr4_supported != 0 || ia32e && value & (1u64 << 5u64) == 0 || value
        & (1u64 << 17u64) != 0 && r.cr4 & (1u64 << 17u64) == 0 && (!ia32e || r.cr3 & 0xfff != 0)
        || value & (1u64 << 23u64) != 0 && r.cr0 & (1u64 << 16u64) == 0;
    let open = ia32e && (value & (1u64 << 12u64) != 0) != (r.cr4 & (1u64 << 12u64) != 0);
    !faults && !open
}

/// Whether a write that leaves CR0 `new_cr0` and CR4 `new_cr4` in the VMCB, whose registers were
/// `r`, needs a fresh ASID (`spec::flush`).
fn flush(r: &Regs, new_cr0: u64, new_cr4: u64) -> (f: bool)
    ensures
        f == spec::flush(*r, new_cr0, new_cr4),
{
    (r.cr0 & (1u64 << 31u64) != 0) != (new_cr0 & (1u64 << 31u64) != 0) || (r.cr4 ^ new_cr4) & 0xb0
        != 0 || r.cr4 & (1u64 << 22u64) == 0 && new_cr4 & (1u64 << 22u64) != 0 || r.cr4 & (1u64
        << 17u64) != 0 && new_cr4 & (1u64 << 17u64) == 0 || (r.cr0 ^ new_cr0) & 0xe001_0000 != 0
}

/// What hv does with a guest's MOV of `value` to CR0 that doesn't exit (`spec::cr0_write`).
fn cr0_write(r: &Regs, owned: Owned, value: u64) -> (a: Access)
    ensures
        a == spec::cr0_write(*r, owned, value),
{
    let new = written(owned, r.cr0, (value & 0xe005_003f) | 0x10);
    if cr0_ok(r, value) && cr0_ok(r, new) {
        let efer = if r.efer & (1u64 << 8u64) != 0 && new & (1u64 << 31u64) != 0 {
            r.efer | 0x400
        } else {
            r.efer & !0x400u64
        };
        Access::Write { cr0: new, cr4: r.cr4, efer, flush: flush(r, new, r.cr4) }
    } else {
        Access::Refused
    }
}

/// What hv does with a guest's MOV of `value` to CR4 that doesn't exit (`spec::cr4_write`).
fn cr4_write(caps: &SvmCaps, r: &Regs, owned: Owned, value: u64) -> (a: Access)
    ensures
        a == spec::cr4_write(*caps, *r, owned, value),
{
    let new = written(owned, r.cr4, value);
    if cr4_ok(caps, r, value) && cr4_ok(caps, r, new) {
        Access::Write { cr0: r.cr0, cr4: new, efer: r.efer, flush: flush(r, r.cr0, new) }
    } else {
        Access::Refused
    }
}

} // verus!
