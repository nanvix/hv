// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T8 for the root's mode switches: a MOV to CR0 or an LMSW that the dispatcher applies (`step`)
//! is a mode switch (hv-virt's `cr0_switch`) from the completed instruction's state (`completed`),
//! so the backend's `Processor::lemma_cr0_switch` keeps the state one that the entry checks
//! accept, and the block that the dispatcher leaves passes them where its controls do.

use vstd::prelude::*;

use hv_partition::root::cr::CR0_NW;
use hv_partition::root::cr::proofs::{lemma_cr0_lmsw, lemma_cr0_write};
use hv_virt::block::ControlBlock;
use hv_virt::guest::spec::cr0_switch;
use hv_virt::processor::Processor;

use super::spec::{completed, cr_state, lmsw, long_mode, mov_to_cr0, resumes, step};
use super::{Cr0Write, CrOp, Exit, ExitInfo, Guest, Observed, Policy, RFLAGS_RF, Reg, Segment, cr};

verus! {

/// The masks of the bits that a mode switch reads, as `bit` has them.
proof fn lemma_masks()
    ensures
        1u64 << 0u64 == 1 && 1u64 << 5u64 == 0x20 && 1u64 << 8u64 == 0x100,
        1u64 << 10u64 == 0x400 && 1u64 << 16u64 == 0x1_0000 && 1u64 << 17u64 == 0x2_0000,
        1u64 << 23u64 == 0x80_0000 && 1u64 << 29u64 == 0x2000_0000 && 1u64 << 30u64 == 0x4000_0000,
        1u64 << 31u64 == 0x8000_0000,
        CR0_NW == 0x2000_0000 && RFLAGS_RF == 0x1_0000,
{
    assert(1u64 << 0u64 == 1 && 1u64 << 5u64 == 0x20 && 1u64 << 8u64 == 0x100) by (bit_vector);
    assert(1u64 << 10u64 == 0x400 && 1u64 << 16u64 == 0x1_0000 && 1u64 << 17u64 == 0x2_0000)
        by (bit_vector);
    assert(1u64 << 23u64 == 0x80_0000 && 1u64 << 29u64 == 0x2000_0000 && 1u64 << 30u64
        == 0x4000_0000) by (bit_vector);
    assert(1u64 << 31u64 == 0x8000_0000) by (bit_vector);
    assert(CR0_NW == 0x2000_0000 && RFLAGS_RF == 0x1_0000) by (compute);
}

/// Completing the root's instruction (`completed`) leaves CR0, CR3, CR4, IA32_EFER, and the
/// segment registers' attributes alone, and RFLAGS.VM, and keeps the activity and NMI blocking.
proof fn lemma_completed(g: Guest, len: u8)
    ensures
        ({
            let c = completed(g, len);
            &&& c.reg(Reg::Cr0) == g.reg(Reg::Cr0) && c.reg(Reg::Cr3) == g.reg(Reg::Cr3)
            &&& c.reg(Reg::Cr4) == g.reg(Reg::Cr4) && c.reg(Reg::Efer) == g.reg(Reg::Efer)
            &&& forall|n: Segment| #[trigger] c.reg(Reg::Attributes(n)) == g.reg(Reg::Attributes(n))
            &&& g.reg(Reg::Rflags) & 0x2_0000 == 0 ==> c.reg(Reg::Rflags) & 0x2_0000 == 0
        }),
{
    lemma_masks();
    let x = g.reg(Reg::Rflags);
    assert(x & 0x2_0000 == 0 ==> (x & !0x1_0000u64) & 0x2_0000 == 0) by (bit_vector);
}

/// A MOV to CR0 of `value` that hv applies leaves CR0 `p`, which is `cr0` with NW clear: bits 5:4
/// set, PG only with PE, WP where CR4 `c4` has CET, and PG as `value` has it.
proof fn lemma_mov_bits(value: u64, cr0: u64, p: u64, c4: u64)
    requires
        cr0 == (value & 0xe005_003f) | 0x10,
        p == cr0 & !0x2000_0000u64,
        value & 0x20 != 0,
        !(value & 0x8000_0000 != 0 && value & 1 == 0),
        !(value & 0x1_0000 == 0 && c4 & 0x80_0000 != 0),
    ensures
        p & !0xc005_000f == 0x30,
        p & 0x8000_0000 != 0 ==> p & 1 != 0,
        c4 & 0x80_0000 != 0 ==> p & 0x1_0000 != 0,
        (p & 0x8000_0000 != 0) == (value & 0x8000_0000 != 0),
{
    assert({
        &&& p & !0xc005_000f == 0x30
        &&& p & 0x8000_0000 != 0 ==> p & 1 != 0
        &&& c4 & 0x80_0000 != 0 ==> p & 0x1_0000 != 0
        &&& (p & 0x8000_0000 != 0) == (value & 0x8000_0000 != 0)
    }) by (bit_vector)
        requires
            cr0 == (value & 0xe005_003f) | 0x10,
            p == cr0 & !0x2000_0000u64,
            value & 0x20 != 0,
            !(value & 0x8000_0000 != 0 && value & 1 == 0),
            !(value & 0x1_0000 == 0 && c4 & 0x80_0000 != 0),
    ;
}

/// The root's MOV to CR0 from `gpr` at CPL 0, where hv applies it (`mov_to_cr0`), is a mode
/// switch from the completed instruction's state, and leaves the root outside PAE paging, which
/// hv refuses (`hv_partition::root::cr`).
proof fn lemma_mov_switch(g: Guest, len: u8, gpr: u8)
    requires
        g.cpl0(),
    ensures
        resumes(mov_to_cr0(g, len, gpr).1) ==> {
            &&& cr0_switch(completed(g, len).state(), mov_to_cr0(g, len, gpr).0.state())
            &&& !mov_to_cr0(g, len, gpr).0.state().pae()
        },
{
    let source = g.reg(Reg::Gpr(gpr));
    let value = if long_mode(g) {
        source
    } else {
        source & 0xffff_ffff
    };
    let s = cr_state(g);
    lemma_cr0_write(s, value);
    if let Cr0Write::Write { cr0, efer } = cr::spec::cr0_write(s, value) {
        let (c, h) = (completed(g, len), mov_to_cr0(g, len, gpr).0);
        lemma_masks();
        lemma_completed(g, len);
        lemma_mov_bits(value, cr0, cr::spec::cr0_runs(cr0), s.cr4);
        assert forall|r: Reg| r != Reg::Cr0 && r != Reg::Efer implies #[trigger] (h.state().reg)(r)
            == (c.state().reg)(r) by {}
    }
}

/// The root's LMSW at CPL 0 (`lmsw`) is a mode switch from the completed instruction's state, and
/// keeps paging as it was.
proof fn lemma_lmsw_switch(g: Guest, len: u8, source: u16)
    requires
        g.cpl0(),
    ensures
        cr0_switch(completed(g, len).state(), lmsw(g, len, source).0.state()),
        lmsw(g, len, source).0.state().pae() == g.state().pae(),
{
    let (c, h) = (completed(g, len), lmsw(g, len, source).0);
    let (o, p) = (g.reg(Reg::Cr0), cr::spec::cr0_lmsw(g.reg(Reg::Cr0), source));
    lemma_masks();
    lemma_completed(g, len);
    lemma_cr0_lmsw(o, source);
    assert(p & 0x8000_0000 == o & 0x8000_0000) by (bit_vector)
        requires
            p & !0xfu64 == o & !0xfu64,
    ;
    assert forall|r: Reg| r != Reg::Cr0 && r != Reg::Efer implies #[trigger] (h.state().reg)(r) == (
    c.state().reg)(r) by {}
}

/// T8 for the root's mode switches: where the root's dispatcher applies a MOV to CR0 or an LMSW
/// that exited at CPL 0 (`Guest::cr_exit_ok`), entering the root again without an exception, the
/// state that it leaves passes the entry checks if the completed instruction's state does
/// (`completed`), and, on backends that read CR3 narrowly outside IA-32e mode (`cr3_narrow`),
/// CR3 is below 4 GiB where the switch leaves that mode (#2563). The dispatcher leaves the root
/// outside PAE paging unless it was there.
pub proof fn lemma_cr0_accepted<P: Processor>(
    cpu: &P,
    g: Guest,
    info: ExitInfo,
    p: Policy,
    o: Observed,
)
    requires
        info.exit matches Exit::CrAccess { cr, .. } && cr == 0,
        g.cr_exit_ok(info.exit),
        P::accepts(cpu.entry_caps(), completed(g, info.insn_len).state()),
        P::cr3_narrow() && g.reg(Reg::Efer) & 0x400 != 0 && step(g, info, p, o).0.reg(Reg::Efer)
            & 0x400 == 0 ==> g.reg(Reg::Cr3) >> 32 == 0,
    ensures
        resumes(step(g, info, p, o).1) ==> {
            &&& P::accepts(cpu.entry_caps(), step(g, info, p, o).0.state())
            &&& step(g, info, p, o).0.state().pae() ==> g.state().pae()
        },
{
    let (len, (h, n)) = (info.insn_len, step(g, info, p, o));
    if resumes(n) {
        lemma_completed(g, len);
        if let Exit::CrAccess { op: CrOp::Write { gpr }, .. } = info.exit {
            lemma_mov_switch(g, len, gpr);
        } else if let Exit::CrAccess { op: CrOp::Lmsw { source }, .. } = info.exit {
            lemma_lmsw_switch(g, len, source);
        }
        cpu.lemma_cr0_switch(completed(g, len).state(), h.state());
    }
}

/// The block that the root's dispatcher leaves after a mode switch that it applies
/// (`lemma_cr0_accepted`) passes the entry checks (`Processor::valid`, which `Processor::check`
/// computes) where its controls do, if it's canonical, with no injection, and with NMI exits
/// beside the NMI window, outside PAE paging as the root was.
pub proof fn lemma_cr0_valid<P: Processor>(
    cpu: &P,
    block: &P::Block,
    g: Guest,
    info: ExitInfo,
    p: Policy,
    o: Observed,
)
    requires
        info.exit matches Exit::CrAccess { cr, .. } && cr == 0,
        g.cr_exit_ok(info.exit),
        P::accepts(cpu.entry_caps(), completed(g, info.insn_len).state()),
        P::cr3_narrow() && g.reg(Reg::Efer) & 0x400 != 0 && step(g, info, p, o).0.reg(Reg::Efer)
            & 0x400 == 0 ==> g.reg(Reg::Cr3) >> 32 == 0,
        resumes(step(g, info, p, o).1),
        block.guest() == step(g, info, p, o).0,
        block.canonical(),
        block.guest().injection is None,
        block.guest().nmi_window ==> block.guest().intercepts.nmi,
        !g.state().pae(),
        cpu.controls_ok(block),
    ensures
        cpu.valid(block),
{
    lemma_cr0_accepted(cpu, g, info, p, o);
    cpu.lemma_valid_splits(block);
}

} // verus!
