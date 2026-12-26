// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why a child's run keeps a checkable record checkable (T7's stage 3b): an entry keeps the bits of
//! CR0 and CR4 that hv owns, their shadows, and the controls, plans no injection after it, and sets
//! no bit of a child's IA32_DEBUGCTL nor halts it (`Processor::enter`); the run's own handlers keep
//! what `record::spec::determined` reads, but for a CR0 write, which sets CR0's bits that hv owns
//! as hv sets them; and the host's handlers change only general registers (`spec::handled`).

use vstd::prelude::*;

use hv_hwspec::cr::{cr0_after_mov, cr4_supported, mov_to_cr0_faults, mov_to_cr4_faults};
use hv_spec::exit::handled::cr::proofs::lemma_cr4_settable;
use hv_spec::exit::handled::cr::{CR4_REFUSED, child_cr4_features};
use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;
use hv_virt::exit::CrOp;
use hv_virt::guest::spec::{Guest, ran};
use hv_virt::guest::{Activity, CHILD_CR0, CHILD_MCE, Reg};
use hv_virt::processor::Processor;

use super::spec::{cr_access, handled, source, vlapic_access};
use super::{Handled, replanned};
use crate::apic::access::{Access, Outcome};
use crate::dispatch::{CR0_PG, CR4_PAE, EFER_LMA, spec_pae_paging};
use crate::exits::{HIDDEN_CR4, OWNED_CR0, OWNED_CR4, cr4_run};
use crate::record::Record;
use crate::record::spec::{admitted, ready, settled};
use crate::root::spec::{completed, cr_state};
use crate::vps::regs::proofs::lemma_cr4_written;
use crate::vps::xsave::spec::xcr0_ok;

verus! {

/// CR0 `y` is as hv sets it, with shadow `shadow` and the backend's fixed bits `f`
/// (`record::spec::determined`), as CR0 `x` is, whatever the bits that hv doesn't own hold: the
/// ones that it owns decide (`OWNED_CR0`), and `f` is at most NE, one of them.
proof fn lemma_cr0(x: u64, y: u64, shadow: u64, f: u64)
    requires
        y & OWNED_CR0 == x & OWNED_CR0,
        x == (((x & !OWNED_CR0) | (shadow & OWNED_CR0)) & !CHILD_CR0) | f,
        f & !0x20u64 == 0,
    ensures
        y == (((y & !OWNED_CR0) | (shadow & OWNED_CR0)) & !CHILD_CR0) | f,
{
    assert(OWNED_CR0 == 0xe000_0020 && CHILD_CR0 == 0x6000_0000) by (compute_only);
    assert(y == (((y & !0xe000_0020u64) | (shadow & 0xe000_0020u64)) & !0x6000_0000u64) | f)
        by (bit_vector)
        requires
            y & 0xe000_0020u64 == x & 0xe000_0020u64,
            x == (((x & !0xe000_0020u64) | (shadow & 0xe000_0020u64)) & !0x6000_0000u64) | f,
            f & !0x20u64 == 0,
    ;
}

/// The CR0 that a child's MOV of a value that leaves CR0 `after` runs with, `after` with CD and
/// NW clear and the backend's fixed bits `f` set, is as hv sets it with shadow `after`'s bits that
/// hv owns (`exits::mov_to_cr0`, `record::spec::determined`).
proof fn lemma_cr0_set(after: u64, f: u64)
    requires
        f & !0x20u64 == 0,
    ensures
        ({
            let actual = (after & !CHILD_CR0) | f;
            actual == (((actual & !OWNED_CR0) | ((after & OWNED_CR0) & OWNED_CR0)) & !CHILD_CR0) | f
        }),
{
    assert(OWNED_CR0 == 0xe000_0020 && CHILD_CR0 == 0x6000_0000) by (compute_only);
    let actual = (after & !0x6000_0000u64) | f;
    assert(actual == (((actual & !0xe000_0020u64) | ((after & 0xe000_0020u64) & 0xe000_0020u64))
        & !0x6000_0000u64) | f) by (bit_vector)
        requires
            actual == (after & !0x6000_0000u64) | f,
            f & !0x20u64 == 0,
    ;
}

/// CR4 `y` is as hv sets it, with any shadow `t` and the backend's fixed bits `f`
/// (`record::spec::determined`), as CR4 `x` is with shadow `s`, whatever the bits that hv doesn't
/// own hold: the ones that it owns decide (`OWNED_CR4`), a child runs with none of them from its
/// shadow (`cr4_run`), and `f` is at most VMXE, one of them.
proof fn lemma_cr4(x: u64, y: u64, s: u64, t: u64, f: u64)
    requires
        y & OWNED_CR4 == x & OWNED_CR4,
        x == cr4_run((x & !OWNED_CR4) | (s & OWNED_CR4), f),
        f & !0x2000u64 == 0,
    ensures
        y == cr4_run((y & !OWNED_CR4) | (t & OWNED_CR4), f),
{
    assert(OWNED_CR4 == 0x1_0388_6040 && CHILD_MCE == 0x40) by (compute_only);
    assert(y == (((y & !0x1_0388_6040u64) | (t & 0x1_0388_6040u64)) & !0x1_0388_6040u64) | 0x40 | f)
        by (bit_vector)
        requires
            y & 0x1_0388_6040u64 == x & 0x1_0388_6040u64,
            x == (((x & !0x1_0388_6040u64) | (s & 0x1_0388_6040u64)) & !0x1_0388_6040u64) | 0x40
                | f,
            f & !0x2000u64 == 0,
    ;
}

/// A CR4 `value` that a child's MOV may set (hv-spec's `child_cr4_features`) sets none of the bits
/// that hv refuses, whose features hv hides (`lemma_cr4_settable`).
pub proof fn lemma_cr4_taken(value: u64)
    ensures
        value & !cr4_supported(child_cr4_features()) == 0 ==> value & HIDDEN_CR4 == 0,
{
    let settable = cr4_supported(child_cr4_features());
    lemma_cr4_settable();
    assert(HIDDEN_CR4 == 0x1_0388_6000 && CR4_REFUSED == 0x1_0388_6000) by (compute_only);
    assert(value & !settable == 0 ==> value & 0x1_0388_6000u64 == 0) by (bit_vector)
        requires
            settable & 0x1_0388_6000u64 == 0,
    ;
}

/// A ready block whose planned events and TSC offset change stays settled, and ready once it
/// plans no injection: what the run does before each entry.
pub proof fn lemma_planned<B: ControlBlock>(before: B, after: B, caps: Caps)
    requires
        ready(before, caps),
        after.guest() == (Guest {
            injection: after.guest().injection,
            interrupt_window: after.guest().interrupt_window,
            nmi_window: after.guest().nmi_window,
            tsc_offset: after.guest().tsc_offset,
            ..before.guest()
        }),
        before.canonical() ==> after.canonical(),
        after.filter_ok(caps) == before.filter_ok(caps),
    ensures
        settled(after, caps),
        after.guest().injection is None ==> ready(after, caps),
{
    reveal(ready);
}

/// Where hv's checks before an entry that injects nothing refuse the block `planned`, which is the
/// ready block `before` with the entry's plan and TSC offset, they refuse the guest's state: it isn't
/// one that they admit (`record::spec::admitted`), since hv's own controls pass the backend's checks
/// (`Processor::lemma_controls_ok`). `after`, the block as it parks, holds the same state.
pub proof fn lemma_not_admitted<P: Processor>(
    cpu: P,
    before: P::Block,
    planned: P::Block,
    after: P::Block,
)
    requires
        ready(before, cpu.caps()),
        replanned(before.guest(), planned.guest()),
        before.canonical() ==> planned.canonical(),
        planned.filter_ok(cpu.caps()) == before.filter_ok(cpu.caps()),
        planned.guest().injection is None,
        spec_pae_paging(planned.guest()) || !cpu.valid(&planned),
        replanned(before.guest(), after.guest()),
    ensures
        !admitted::<P>(cpu.entry_caps()).contains(after.guest().state()),
{
    reveal(replanned);
    lemma_planned(before, planned, cpu.caps());
    let (g, state) = (planned.guest(), after.guest().state());
    assert(g.state().reg =~= state.reg);
    assert(CR0_PG == 0x8000_0000 && CR4_PAE == 0x20 && EFER_LMA == 0x400) by (compute_only);
    assert(spec_pae_paging(g) == state.pae());
    if !state.pae() {
        cpu.lemma_valid_splits(&planned);
        cpu.lemma_controls_ok(&planned);
    }
}

/// A ready block that keeps CR0, CR4, the rest of its guest but its other registers and its
/// interrupt shadow, and its IA32_DEBUGCTL, or turns it to 0, and its activity, or takes one that
/// isn't halted, stays ready: what exception deliveries, completed instructions, and shutdowns do,
/// and making the VP active (`vps::regs::activate`).
pub proof fn lemma_kept<B: ControlBlock>(before: B, after: B, caps: Caps)
    requires
        ready(before, caps),
        after.guest() == (Guest {
            regs: after.guest().regs,
            shadow: after.guest().shadow,
            activity: after.guest().activity,
            ..before.guest()
        }),
        after.guest().reg(Reg::Cr0) == before.guest().reg(Reg::Cr0),
        after.guest().reg(Reg::Cr4) == before.guest().reg(Reg::Cr4),
        after.guest().reg(Reg::DebugCtl) == before.guest().reg(Reg::DebugCtl) || after.guest().reg(
            Reg::DebugCtl,
        ) == 0,
        after.guest().activity == before.guest().activity || after.guest().activity
            != Activity::Halted,
        before.canonical() ==> after.canonical(),
        after.filter_ok(caps) == before.filter_ok(caps),
    ensures
        ready(after, caps),
{
    reveal(ready);
}

/// A block that keeps a ready one's guest, canonical form, and filter is ready: what loading and
/// clearing it do, and the host's switch, which may write the SYSCALL MSRs that the block holds
/// (`Host::enter`).
pub proof fn lemma_same_guest<B: ControlBlock>(before: B, after: B, caps: Caps)
    requires
        after.guest() == (Guest { syscall: after.guest().syscall, ..before.guest() }),
        before.canonical() ==> after.canonical(),
        after.filter_ok(caps) == before.filter_ok(caps),
    ensures
        ready(before, caps) ==> ready(after, caps),
{
    reveal(ready);
}

/// A ready block that sets register `r`, other than CR0, CR4, and IA32_DEBUGCTL, stays ready.
pub proof fn lemma_set<B: ControlBlock>(before: B, after: B, caps: Caps, r: Reg, v: u64)
    requires
        ready(before, caps),
        after.guest() == before.guest().with_reg(r, v),
        r != Reg::Cr0 && r != Reg::Cr4 && r != Reg::DebugCtl,
        before.canonical() ==> after.canonical(),
        after.filter_ok(caps) == before.filter_ok(caps),
    ensures
        ready(after, caps),
{
    lemma_kept(before, after, caps);
}

/// Serving a stage B VP's access to its vLAPIC (`vlapic_access`) changes only registers and the
/// interrupt shadow of its guest, so its record stays well formed, with the same intercepts and
/// activity, and its VP runs as before (`Record::runs_as`).
pub proof fn lemma_vlapic_access<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    access: Access,
    o: Outcome,
    gpr: u8,
    len: u8,
)
    requires
        after == (Record { block: after.block, ..before }),
        after.block.placement() == before.block.placement(),
        after.block.guest() == vlapic_access(before.block.guest(), access, o, gpr, len),
    ensures
        before.wf() ==> after.wf(),
        after.block.guest().intercepts == before.block.guest().intercepts,
        after.block.guest().activity == before.block.guest().activity,
        after.runs_as(before),
{
    reveal(vlapic_access);
}

/// A ready block whose instruction completes stays ready (`root::spec::completed`).
pub proof fn lemma_completed<B: ControlBlock>(before: B, after: B, caps: Caps, len: u8)
    requires
        ready(before, caps),
        after.guest() == completed(before.guest(), len),
        before.canonical() ==> after.canonical(),
        after.filter_ok(caps) == before.filter_ok(caps),
    ensures
        ready(after, caps),
{
    lemma_kept(before, after, caps);
}

/// A ready block that shuts down stays ready.
pub proof fn lemma_shut<B: ControlBlock>(before: B, after: B, caps: Caps)
    requires
        ready(before, caps),
        after.guest() == (Guest { activity: Activity::Shutdown, ..before.guest() }),
        before.canonical() ==> after.canonical(),
        after.filter_ok(caps) == before.filter_ok(caps),
    ensures
        ready(after, caps),
{
    lemma_kept(before, after, caps);
}

/// An entry of a settled block leaves it ready (`Processor::enter`): `ran` keeps the bits of CR0
/// and CR4 that hv owns, their shadows, and the controls, and plans no injection, and a child's run
/// sets no bit of IA32_DEBUGCTL, which is 0, and doesn't halt a VP that wasn't halted. So CR4.MCE
/// stays set, too, as the VP's next entry needs it (`Guest::child_owned`).
pub proof fn lemma_ran<B: ControlBlock>(before: B, after: B, caps: Caps)
    requires
        settled(before, caps),
        ran(before.guest(), after.guest()),
        after.guest().reg(Reg::DebugCtl) & !before.guest().reg(Reg::DebugCtl) == 0,
        before.guest().activity != Activity::Halted ==> after.guest().activity != Activity::Halted,
        before.canonical() ==> after.canonical(),
        after.filter_ok(caps) == before.filter_ok(caps),
    ensures
        ready(after, caps),
        before.guest().child_owned() ==> after.guest().child_owned(),
{
    reveal(ready);
    let (g, h, f) = (before.guest(), after.guest(), B::spec_fixed());
    B::lemma_fixed();
    let (x, y, mask) = (g.reg(Reg::Cr4), h.reg(Reg::Cr4), g.cr4_owned.mask);
    assert(CHILD_MCE == 0x40) by (compute_only);
    assert(mask & 0x40 == 0x40 && x & 0x40 == 0x40 ==> y & 0x40 == 0x40) by (bit_vector)
        requires
            y & mask == x & mask,
    ;
    lemma_cr0(g.reg(Reg::Cr0), h.reg(Reg::Cr0), g.cr0_owned.shadow, f.cr0);
    lemma_cr4(g.reg(Reg::Cr4), h.reg(Reg::Cr4), g.cr4_owned.shadow, h.cr4_owned.shadow, f.cr4);
    let debugctl = h.reg(Reg::DebugCtl);
    assert(debugctl & !0u64 == 0 ==> debugctl == 0) by (bit_vector);
}

/// The run's handling of a control-register access keeps a ready block ready (`spec::cr_access`):
/// a CR8 access at most sets a general register and completes the instruction, and a write of CR0
/// or CR4 sets the register's bits that hv owns as hv sets them, with their shadow.
pub proof fn lemma_cr_access<B: ControlBlock>(
    before: B,
    after: B,
    caps: Caps,
    cr8: (u8, u8),
    cr: u8,
    op: CrOp,
    len: u8,
    h: Handled,
)
    requires
        ready(before, caps),
        (after.guest(), cr8.1, h) == cr_access(before.guest(), cr8.0, cr, op, len, B::spec_fixed()),
        before.canonical() ==> after.canonical(),
        after.filter_ok(caps) == before.filter_ok(caps),
    ensures
        ready(after, caps),
{
    reveal(ready);
    let (g, f) = (before.guest(), B::spec_fixed());
    B::lemma_fixed();
    match op {
        CrOp::Write { gpr } => {
            let value = source(g, gpr);
            if cr == 0 && !mov_to_cr0_faults(cr_state(g), value) {
                lemma_cr0_set(cr0_after_mov(value), f.cr0);
            }
            if cr == 4 && !mov_to_cr4_faults(child_cr4_features(), cr_state(g), value) {
                lemma_cr4_written(value, f.cr4);
            }
        },
        _ => {},
    }
}

/// The host's handling of an exit keeps a ready block ready: it changes only general registers,
/// and completes the instruction (`spec::handled`).
pub proof fn lemma_handled<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    caps: Caps,
    done: bool,
    len: u8,
)
    requires
        ready(before.block, caps),
        handled(before, after, done, len),
    ensures
        ready(after.block, caps),
{
    reveal(ready);
    reveal(handled);
    let g = if done {
        completed(before.block.guest(), len)
    } else {
        before.block.guest()
    };
    assert(after.block.guest().reg(Reg::Cr0) == g.reg(Reg::Cr0));
    assert(after.block.guest().reg(Reg::Cr4) == g.reg(Reg::Cr4));
    assert(after.block.guest().reg(Reg::DebugCtl) == g.reg(Reg::DebugCtl));
}

/// The host's handling of an exit keeps the record's limits, and an XCR0 that XSETBV loads for its
/// XSAVE components (`spec::handled`), as DispatchVp's invariant needs (`Record::parkable`).
pub proof fn lemma_handled_xcr0<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    done: bool,
    len: u8,
)
    requires
        handled(before, after, done, len),
    ensures
        after.limits == before.limits,
        xcr0_ok(before.xcr0, before.limits.features) ==> xcr0_ok(
            after.xcr0,
            before.limits.features,
        ),
{
    reveal(handled);
}

/// The host's handling of an exit keeps what the record's view holds besides the VP's registers
/// (`super::steady`), since it sets only registers, XCR0 and IA32_XSS (`spec::handled`).
pub proof fn lemma_handled_steady<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    done: bool,
    len: u8,
)
    requires
        handled(before, after, done, len),
    ensures
        super::steady(before, after),
{
    reveal(handled);
}

} // verus!
