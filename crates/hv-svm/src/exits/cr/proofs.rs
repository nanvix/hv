// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What completing a guest's access to a control register keeps. hv-svm exits on an access to
//! CR0 or CR4 only where hv-virt's interface says (`lemma_exits`, and with hv-virt's own
//! `Guest::cr_exit_ok`, `lemma_cr_exit_ok`), which `Processor::enter`'s promise of CR exits needs;
//! a completed write keeps hv's bits (`lemma_writes_keep_owned`), so that the instruction's
//! retirement and then the write are a run of the guest (`lemma_ran_trans`), as
//! `exits::spec::handled` asks; SMSW's result is one that the instruction's model allows
//! (`lemma_smsw`); and LMSW and CLTS never need a fresh ASID (`lemma_low_cr0_writes`).

use hv_hwspec::insn::{Insn, Mode, cr_moved, smsw_writes};
use hv_hwspec::svm::caps::SvmCaps;
use hv_hwspec::svm::cr::proofs::lemma_low_cr0_no_flush;
use hv_virt::exit::{CrOp, Exit};
use hv_virt::guest::spec::{Guest, ran};
use hv_virt::guest::{Owned, Reg, Segment};
use vstd::prelude::*;

use super::spec::{access, clts_exits, lmsw_exits, outside_cpl0, smsw, write_exits, written};
use super::{Access, Regs};
use crate::block::complete::mode;

verus! {

/// hv-virt's `ran` composes: a run from `a` to `b` and one from `b` to `c` are one from `a` to
/// `c`. A completion is the instruction's retirement, then the access's write.
pub proof fn lemma_ran_trans(a: Guest, b: Guest, c: Guest)
    requires
        ran(a, b),
        ran(b, c),
    ensures
        ran(a, c),
{
}

/// What hv writes to a register keeps the bits that hv owns as they were.
pub proof fn lemma_written_keeps(owned: Owned, actual: u64, view: u64)
    ensures
        written(owned, actual, view) & owned.mask == actual & owned.mask,
{
    let m = owned.mask;
    assert(((view & !m) | (actual & m)) & m == actual & m) by (bit_vector);
}

/// A completed write keeps hv's bits of CR0 and CR4 as they were, which hv-virt's `ran` asks.
pub proof fn lemma_writes_keep_owned(
    caps: SvmCaps,
    r: Regs,
    owned: (Owned, Owned),
    mode: Mode,
    insn: Insn,
    gpr: u64,
    size: u8,
)
    ensures
        access(caps, r, owned, mode, insn, gpr, size) matches Access::Write { cr0, cr4, .. } ==> {
            &&& cr0 & owned.0.mask == r.cr0 & owned.0.mask
            &&& cr4 & owned.1.mask == r.cr4 & owned.1.mask
        },
{
    let (cr0, cr4) = owned;
    assert forall|view: u64| #[trigger]
        written(cr0, r.cr0, view) & cr0.mask == r.cr0 & cr0.mask by {
        lemma_written_keeps(cr0, r.cr0, view);
    }
    assert forall|view: u64| #[trigger]
        written(cr4, r.cr4, view) & cr4.mask == r.cr4 & cr4.mask by {
        lemma_written_keeps(cr4, r.cr4, view);
    }
}

/// Whether hv-virt's interface says that access `op` to control register `cr` exits, with hv's
/// ownership `owned` of CR0's and CR4's bits, in code `mode`, where `gpr` is the value of the
/// general register that the access names (hv-virt's `Guest::cr_access_exits` for CR0 and CR4,
/// #1571, as `lemma_cr_exit_ok` shows): a MOV to the register where its operand differs from
/// what the guest reads in a bit that hv owns, LMSW and CLTS by `lmsw_exits` and `clts_exits`, and
/// never a read. It says nothing of the other control registers.
pub open spec fn interface_exits(
    cr: u8,
    op: CrOp,
    owned: (Owned, Owned),
    mode: Mode,
    gpr: u64,
) -> bool {
    (cr == 0 || cr == 4) ==> match op {
        CrOp::Write { .. } => if cr == 0 {
            write_exits(owned.0, cr_moved(mode, gpr))
        } else {
            write_exits(owned.1, cr_moved(mode, gpr))
        },
        CrOp::Read { .. } => false,
        CrOp::Lmsw { source } => cr == 0 && lmsw_exits(owned.0, source),
        CrOp::Clts => cr == 0 && clts_exits(owned.0),
    }
}

/// hv-svm reports an access to a control register as an exit only as the interface's CR access,
/// and, for CR0 and CR4, only where the interface says that it exits (`interface_exits`).
pub proof fn lemma_exits(
    caps: SvmCaps,
    r: Regs,
    owned: (Owned, Owned),
    mode: Mode,
    insn: Insn,
    gpr: u64,
    size: u8,
)
    ensures
        access(caps, r, owned, mode, insn, gpr, size) matches Access::Exit(e) ==> {
            &&& e is CrAccess
            &&& e matches Exit::CrAccess { cr, op } ==> interface_exits(cr, op, owned, mode, gpr)
        },
{
}

/// What hv writes to SMSW's destination register is one of the results that SMSW's model allows,
/// in every mode and at every operand size.
pub proof fn lemma_smsw(mode: Mode, size: u8, cr0: u64, old: u64)
    ensures
        smsw_writes(mode, size as nat, cr0, old, smsw(size, cr0, old)),
{
}

/// LMSW and CLTS, which change only CR0's bits 3:0, never need a fresh ASID.
pub proof fn lemma_low_cr0_writes(
    caps: SvmCaps,
    r: Regs,
    owned: (Owned, Owned),
    mode: Mode,
    insn: Insn,
    gpr: u64,
    size: u8,
)
    requires
        insn is Clts || insn is Lmsw,
    ensures
        access(caps, r, owned, mode, insn, gpr, size) matches Access::Write { flush, .. }
            ==> !flush,
{
    let (a, m, s) = (r.cr0, owned.0.mask, owned.0.shadow);
    if insn is Clts {
        let n = (((((a & !m) | (s & m)) & !0x8u64) & !m) | (a & m));
        assert((a ^ n) & !0xfu64 == 0) by (bit_vector)
            requires
                n == (((((a & !m) | (s & m)) & !0x8u64) & !m) | (a & m)),
        ;
        lemma_low_cr0_no_flush(a, n, r.cr4);
    } else {
        let v = (gpr as u16) as u64;
        let view = (a & !m) | (s & m);
        let n = (((view & !0xfu64) | (v & 0xf) | (view & 1)) & !m) | (a & m);
        assert((a ^ n) & !0xfu64 == 0) by (bit_vector)
            requires
                view == (a & !m) | (s & m),
                n == (((view & !0xfu64) | (v & 0xf) | (view & 1)) & !m) | (a & m),
        ;
        lemma_low_cr0_no_flush(a, n, r.cr4);
    }
}

/// What hv-svm reports as an access to CR0 or CR4 exits where hv-virt's interface says it does
/// (`Guest::cr_exit_ok`), which `Processor::enter` promises of every exit, unless it's an access
/// to CR0 outside CPL 0 (`spec::outside_cpl0`), which `complete` refuses: for guest `g`, in its
/// code mode, with the general register that `insn` names, `n`, as `g` holds it. This stack's
/// predicates (`spec::write_exits`, `lmsw_exits`, and `clts_exits`) are `Owned`'s, and the
/// operand that `cr_moved` takes in `g`'s code mode is `Guest::cr_operand`'s.
pub proof fn lemma_cr_exit_ok(caps: SvmCaps, r: Regs, g: Guest, insn: Insn, n: u8, size: u8)
    requires
        insn matches Insn::MovToCr { gpr, .. } ==> gpr == n,
    ensures
        access(
            caps,
            r,
            (g.cr0_owned, g.cr4_owned),
            mode(g),
            insn,
            g.reg(Reg::Gpr(n)),
            size,
        ) matches Access::Exit(e) ==> g.cr_exit_ok(e) || outside_cpl0(g, e),
{
    let (efer, cs) = (g.reg(Reg::Efer), g.reg(Reg::Attributes(Segment::Cs)));
    assert((efer & (1u64 << 10u64) != 0) == (efer & 0x400 != 0)) by (bit_vector);
    assert((cs & (1u64 << 13u64) != 0) == (cs & 0x2000 != 0)) by (bit_vector);
    assert((mode(g) is Long) == g.mode64());
}

} // verus!
