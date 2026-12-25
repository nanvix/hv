// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What completing a guest's access to a control register does (`exits::cr::access`), by
//! hv-hwspec's models of the instructions (`insn`) and of their effects under SVM (`svm::cr`).

use hv_hwspec::cr::{CrState, cr0_after_mov, efer_after_mov_to_cr0};
use hv_hwspec::insn::{Insn, Mode, cr_moved, lmsw_cr0};
use hv_hwspec::svm::caps::SvmCaps;
use hv_hwspec::svm::cr::{
    clts_cr0, flushes_all, mov_to_cr0_faults, mov_to_cr4_faults, vmm_must_flush,
};
use hv_virt::block::ControlBlock;
use hv_virt::exit::{CrOp, Exit};
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Owned, Reg, Segment};
use vstd::prelude::*;

use super::{Access, Regs};
use crate::block::Block;
use crate::block::complete::{completed, mode};
use crate::exits::Handled;

verus! {

/// Whether the guest's MOV of `value` to a register of which hv owns bits `owned` exits, as
/// hv-virt's interface says: exactly when `value` differs from what the guest reads in a bit that
/// hv owns: hv-virt's `Owned::write_exits` (#1545), as `proofs::lemma_cr_exit_ok` uses.
pub open spec fn write_exits(owned: Owned, value: u64) -> bool {
    (value ^ owned.shadow) & owned.mask != 0
}

/// Whether the guest's LMSW of `source` exits, with hv's ownership `owned` of CR0's bits: where hv
/// owns PE and `source` sets it while the guest reads it clear, or where hv owns one of bits 3:1
/// in which `source` differs from what the guest reads (hv-virt's `Owned::lmsw_exits`, #1545).
pub open spec fn lmsw_exits(owned: Owned, source: u16) -> bool {
    let v = source as u64;
    ||| owned.mask & 1 != 0 && v & 1 != 0 && owned.shadow & 1 == 0
    ||| (v ^ owned.shadow) & owned.mask & 0xe != 0
}

/// Whether the guest's CLTS exits, with hv's ownership `owned` of CR0's bits: where hv owns TS and
/// the guest reads it set (hv-virt's `Owned::clts_exits`, #1545).
pub open spec fn clts_exits(owned: Owned) -> bool {
    owned.mask & 8 != 0 && owned.shadow & 8 != 0
}

/// Whether exit `e` is an access to CR0 by guest `g` outside CPL 0 (`Guest::cpl0`), where the
/// processor faults before the intercept (APM Vol. 2 Table 15-7), so `complete` refuses it.
pub open spec fn outside_cpl0(g: Guest, e: Exit) -> bool {
    e matches Exit::CrAccess { cr, .. } && cr == 0 && !g.cpl0()
}

/// The state that the processor checks a write against before the intercept: the VMCB's registers
/// `r`.
pub open spec fn state(r: Regs) -> CrState {
    CrState { cr0: r.cr0, cr3: r.cr3, cr4: r.cr4, efer: r.efer, cs_l: r.cs_l, tr_16bit: r.tr_16bit }
}

/// The value that hv writes to a register whose value is `actual`, for the guest's new view `view`
/// of it: the view's bits where hv doesn't own them, and its own value's elsewhere.
pub open spec fn written(owned: Owned, actual: u64, view: u64) -> u64 {
    (view & !owned.mask) | (actual & owned.mask)
}

/// Whether a write that leaves CR0 `new_cr0` and CR4 `new_cr4`, over the VMCB's registers `r`,
/// needs a fresh ASID: where the write would flush the TLB natively (`flushes_all`), or where
/// §15.16 makes a VMM that changes the register flush (`vmm_must_flush`), since VMRUN loads CR0
/// and CR4 without flushing.
pub open spec fn flush(r: Regs, new_cr0: u64, new_cr4: u64) -> bool {
    flushes_all(r.cr0, new_cr0, r.cr4, new_cr4) || vmm_must_flush(r.cr0, new_cr0, r.cr4, new_cr4)
}

/// What hv does with a guest's MOV of `value` to CR0 that doesn't exit, with hv's ownership
/// `owned` of CR0's bits: the processor's write (`cr0_after_mov`), with hv's bits kept, and
/// EFER.LMA following PG under LME (`efer_after_mov_to_cr0`), if the APM decides that both the
/// guest's MOV and the value that hv writes don't fault. Otherwise hv refuses it: the processor
/// should have faulted before the intercept, or the APM leaves the outcome open.
pub open spec fn cr0_write(r: Regs, owned: Owned, value: u64) -> Access {
    let new = written(owned, r.cr0, cr0_after_mov(value));
    if mov_to_cr0_faults(state(r), value) == Some(false) && mov_to_cr0_faults(state(r), new)
        == Some(false) {
        Access::Write {
            cr0: new,
            cr4: r.cr4,
            efer: efer_after_mov_to_cr0(state(r), new),
            flush: flush(r, new, r.cr4),
        }
    } else {
        Access::Refused
    }
}

/// What hv does with a guest's MOV of `value` to CR4 that doesn't exit, with hv's ownership
/// `owned` of CR4's bits, on a processor with capabilities `caps`: the write, with hv's bits kept,
/// if the APM decides that both the guest's MOV and the value that hv writes don't fault.
/// Otherwise hv refuses it, as for CR0.
pub open spec fn cr4_write(caps: SvmCaps, r: Regs, owned: Owned, value: u64) -> Access {
    let new = written(owned, r.cr4, value);
    if mov_to_cr4_faults(caps, state(r), value) == Some(false) && mov_to_cr4_faults(
        caps,
        state(r),
        new,
    ) == Some(false) {
        Access::Write { cr0: r.cr0, cr4: new, efer: r.efer, flush: flush(r, r.cr0, new) }
    } else {
        Access::Refused
    }
}

/// What hv writes to SMSW's destination register, whose value was `old`, at operand size `size`,
/// with CR0 `cr0` as the guest reads it: a result that `insn::smsw_writes` allows in every mode
/// (`proofs::lemma_smsw`).
pub open spec fn smsw(size: u8, cr0: u64, old: u64) -> u64 {
    if size == 64 {
        cr0
    } else if size == 32 {
        cr0 & 0xffff_ffff
    } else {
        (old & !0xffffu64) | (cr0 & 0xffff)
    }
}

/// What hv does with a guest's access `insn` to a control register, with the VMCB's registers
/// `r`, on a processor with capabilities `caps`, with hv's ownership `owned` of CR0's and CR4's
/// bits, in code `mode`; `gpr` is the value of the general register that `insn` names, and `size`
/// the instruction's operand size:
/// - a read of CR0 or CR4, or SMSW, is completed with what the guest reads (`Owned::visible`);
/// - a MOV to CR0 or CR4, LMSW, and CLTS exit where the interface says (`write_exits`,
///   `lmsw_exits`, and `clts_exits`), and are completed otherwise, by the processor's model;
/// - an access to another control register exits;
/// - any other instruction is refused.
pub open spec fn access(
    caps: SvmCaps,
    r: Regs,
    owned: (Owned, Owned),
    mode: Mode,
    insn: Insn,
    gpr: u64,
    size: u8,
) -> Access {
    let (cr0, cr4) = owned;
    match insn {
        Insn::MovFromCr { cr, gpr: n } => if cr == 0 {
            Access::Read { gpr: n, value: cr_moved(mode, cr0.visible(r.cr0)) }
        } else if cr == 4 {
            Access::Read { gpr: n, value: cr_moved(mode, cr4.visible(r.cr4)) }
        } else {
            Access::Exit(Exit::CrAccess { cr, op: CrOp::Read { gpr: n } })
        },
        Insn::MovToCr { cr, gpr: n } => {
            let value = cr_moved(mode, gpr);
            if cr == 0 && !write_exits(cr0, value) {
                cr0_write(r, cr0, value)
            } else if cr == 4 && !write_exits(cr4, value) {
                cr4_write(caps, r, cr4, value)
            } else {
                Access::Exit(Exit::CrAccess { cr, op: CrOp::Write { gpr: n } })
            }
        },
        Insn::Clts => if clts_exits(cr0) {
            Access::Exit(Exit::CrAccess { cr: 0, op: CrOp::Clts })
        } else {
            let new = written(cr0, r.cr0, clts_cr0(cr0.visible(r.cr0)));
            Access::Write { cr0: new, cr4: r.cr4, efer: r.efer, flush: flush(r, new, r.cr4) }
        },
        Insn::Lmsw { .. } => {
            let source = gpr as u16;
            if lmsw_exits(cr0, source) {
                Access::Exit(Exit::CrAccess { cr: 0, op: CrOp::Lmsw { source } })
            } else {
                let new = written(cr0, r.cr0, lmsw_cr0(cr0.visible(r.cr0), source as u64));
                Access::Write { cr0: new, cr4: r.cr4, efer: r.efer, flush: flush(r, new, r.cr4) }
            }
        },
        Insn::Smsw { gpr: n } => Access::Read {
            gpr: n,
            value: smsw(size, cr0.visible(r.cr0), gpr),
        },
        _ => Access::Refused,
    }
}

/// The VMCB's registers that `access` reads, in guest `g`: TR's type 1 or 3 is a 16-bit TSS.
pub open spec fn regs(g: Guest) -> Regs {
    let tr = g.reg(Reg::Attributes(Segment::Tr)) & 0xf;
    Regs {
        cr0: g.reg(Reg::Cr0),
        cr3: g.reg(Reg::Cr3),
        cr4: g.reg(Reg::Cr4),
        efer: g.reg(Reg::Efer),
        cs_l: g.reg(Reg::Attributes(Segment::Cs)) & 0x2000 != 0,
        tr_16bit: tr == 1 || tr == 3,
    }
}

/// The general register that access `insn` names: 0 for CLTS, which names none.
pub open spec fn operand(insn: Insn) -> u8 {
    match insn {
        Insn::MovToCr { gpr, .. } => gpr,
        Insn::MovFromCr { gpr, .. } => gpr,
        Insn::Lmsw { gpr } => gpr,
        Insn::Smsw { gpr } => gpr,
        _ => 0,
    }
}

/// Guest `g` once hv completes access `insn`, of `len` bytes and operand size `size`, on a processor
/// with capabilities `caps` (`cr_handled`), or None where it doesn't: the access exits, or hv
/// refuses it.
pub open spec fn done(caps: SvmCaps, g: Guest, insn: Insn, len: u8, size: u8) -> Option<Guest> {
    let n = operand(insn);
    match access(
        caps,
        regs(g),
        (g.cr0_owned, g.cr4_owned),
        mode(g),
        insn,
        g.reg(Reg::Gpr(n)),
        size,
    ) {
        Access::Read { gpr, value } if n < 16 => Some(
            completed(g, len).with_reg(Reg::Gpr(gpr), value),
        ),
        Access::Write { cr0, cr4, efer, .. } if n < 16 => Some(
            completed(g, len).with_reg(Reg::Cr0, cr0).with_reg(Reg::Cr4, cr4).with_reg(
                Reg::Efer,
                efer,
            ),
        ),
        _ => None,
    }
}

/// What completing access `insn`, of `len` bytes and operand size `size`, on a processor with
/// capabilities `caps`, does to block `old`, giving `new`, by its result `h`: as `access` decides
/// it from the guest's registers. An exit is the access's, but one to CR0 outside CPL 0
/// (`outside_cpl0`) and a refusal are unsupported, as is a general register that the decoder
/// can't name. A read retires the instruction and writes the register; a write retires it, then
/// writes CR0, CR4, and EFER, and asks for a fresh ASID where `access` says.
pub open spec fn cr_handled(
    caps: SvmCaps,
    old: Block,
    new: Block,
    insn: Insn,
    len: u8,
    size: u8,
    h: Handled,
) -> bool {
    let g = old.guest();
    let n = operand(insn);
    if n >= 16 {
        h is Unsupported
    } else {
        match access(
            caps,
            regs(g),
            (g.cr0_owned, g.cr4_owned),
            mode(g),
            insn,
            g.reg(Reg::Gpr(n)),
            size,
        ) {
            Access::Exit(e) => if outside_cpl0(g, e) {
                h is Unsupported
            } else {
                h == Handled::Exit(e)
            },
            Access::Refused => h is Unsupported,
            Access::Read { gpr, value } => {
                &&& h is Completed
                &&& new.guest() == completed(g, len).with_reg(Reg::Gpr(gpr), value)
            },
            Access::Write { cr0, cr4, efer, flush } => {
                &&& h is Completed
                &&& new.guest() == completed(g, len).with_reg(Reg::Cr0, cr0).with_reg(
                    Reg::Cr4,
                    cr4,
                ).with_reg(Reg::Efer, efer)
                &&& flush ==> new.asid_flush_requested()
            },
        }
    }
}

} // verus!
