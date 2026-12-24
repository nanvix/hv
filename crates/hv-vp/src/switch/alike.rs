// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a child's VP's run depends on, as T6 needs it: two records whose views hold the same
//! registers load the same values into every register that the child reaches and the model holds
//! (`lemma_same_view`), and hv plans their next entries from the same inputs (`lemma_same_plan`).
//!
//! hv plans an entry (`child::run`, `hv_virt::event::plan`) from:
//! - the delivery to redo, which the view holds as its pending interruption;
//! - what blocks events, which it holds as RFLAGS.IF and the interrupt state;
//! - the task priority, which holds asserted interrupts back and which the VMM's interrupt window
//!   reads, and which it holds as CR8;
//! - whether the entry delivers a debug exception first, which it holds as the pending debug
//!   exceptions and DR7;
//! - the VP's asserted events, which its slot keeps and the view takes as they are.
//!
//! So the event that hv injects is a function of the child's view too (`lemma_plan_inputs`).
//!
//! The control block's guest registers, which the backend's entry checks read, are a function of
//! the view as well (`block_reg`, `lemma_block_regs`), as DispatchVp's acceptance needs (T7, T8).

use vstd::prelude::*;

use hv_abi_verus::register::interrupt_state;
use hv_abi_verus::register::register_name as name;
use hv_hwspec::regs::Reg as HwReg;
use hv_spec::abi::reg_value;
use hv_spec::prim::Regs;
use hv_spec::state::Event;
use hv_virt::block::ControlBlock;
use hv_virt::event::spec::debug_pending;
use hv_virt::event::{Injection, Interruptibility};
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Fixed, Reg};

use super::spec::reachable;
use super::view::{
    cr0_run, cr4_run, hv_owned, lemma_held, lemma_loaded, loaded, modeled, segment_name,
};
use crate::exits::OWNED_CR4;
use crate::record::Record;
use crate::vps::regs::Loc;
use crate::vps::regs::spec::{
    delivery, event_bits, interrupt_bits, interruption, loc, name_of, pending_bits, plain,
    segment_bits, table_bits,
};

verus! {

/// Two records whose views hold the same registers have the world switch load the same values into
/// every register that a child reaches and the model holds: what it must load for a child's run is
/// a function of its view (T6). The model doesn't hold IA32_SPEC_CTRL, so `reachable` takes the
/// case where hv switches it, which reaches the most.
pub proof fn lemma_same_view<B: ControlBlock>(
    rec1: Record<B>,
    events1: Set<Event>,
    rec2: Record<B>,
    events2: Set<Event>,
    r: HwReg,
)
    requires
        hv_owned(rec1),
        hv_owned(rec2),
        rec1.view(events1).regs == rec2.view(events2).regs,
        reachable(r, true),
        modeled(r),
    ensures
        loaded(rec1, r) == loaded(rec2, r),
{
    lemma_loaded(rec1, events1, r);
    lemma_loaded(rec2, events2, r);
}

/// Delivery `redo` reads back from its TLFS pending interruption: a software event's instruction
/// length fits the interruption's 4 bits, as an instruction's length does.
pub open spec fn redo_wf(redo: Option<Injection>) -> bool {
    match redo {
        Some(Injection::Software { insn_len, .. }) => insn_len < 16,
        _ => true,
    }
}

/// What blocks events for a VP whose registers are `regs`: RFLAGS.IF, and its interrupt state's
/// shadow and NMI blocking.
pub open spec fn blocking(regs: Regs) -> Interruptibility {
    let state = reg_value(regs, name::INTERRUPT_STATE.0 as nat) as u64;
    Interruptibility {
        interrupt_flag: reg_value(regs, name::RFLAGS.0 as nat) as u64 & 0x200 != 0,
        shadow: state & interrupt_state::INTERRUPT_SHADOW != 0,
        nmi_blocked: state & interrupt_state::NMI_MASKED != 0,
    }
}

/// Whether the next entry of a VP whose registers are `regs` delivers a debug exception first: its
/// pending debug exceptions hold a single step, or a breakpoint that its DR7 enables
/// (`hv_virt::event::debug_pending`).
pub open spec fn debug_of(regs: Regs) -> bool {
    debug_pending(
        reg_value(regs, name::PENDING_DEBUG_EXCEPTION.0 as nat) as u64,
        reg_value(regs, name::DR7.0 as nat) as u64,
    )
}

/// A TLFS pending interruption reads back as its event's kind, vector, and instruction length.
proof fn lemma_event_bits(kind: u64, vector: u8, insn_len: u8)
    requires
        kind < 8,
        insn_len < 16,
    ensures
        event_bits(kind, vector, insn_len) & 1 == 1,
        event_bits(kind, vector, insn_len) & 0x10 == 0,
        event_bits(kind, vector, insn_len) < 0x100_0000,
        (event_bits(kind, vector, insn_len) >> 1u64) & 7 == kind,
        (event_bits(kind, vector, insn_len) >> 16u64) as u8 == vector,
        ((event_bits(kind, vector, insn_len) >> 5u64) & 0xf) as u8 == insn_len,
{
    let v = event_bits(kind, vector, insn_len);
    assert(v == 1u64 | (kind << 1u64) | (((insn_len & 0xf) as u64) << 5u64) | ((vector as u64)
        << 16u64));
    let (x, l) = (vector as u64, insn_len as u64);
    assert(((insn_len & 0xf) as u64) == l) by (bit_vector)
        requires
            insn_len < 16,
            l == insn_len as u64,
    ;
    let w = 1u64 | (kind << 1u64) | (l << 5u64) | (x << 16u64);
    assert(w & 1 == 1 && w & 0x10 == 0 && w < 0x100_0000 && (w >> 1u64) & 7 == kind && (w >> 16u64)
        & 0xff == x && (w >> 5u64) & 0xf == l) by (bit_vector)
        requires
            kind < 8,
            l < 16,
            x < 0x100,
            w == 1u64 | (kind << 1u64) | (l << 5u64) | (x << 16u64),
    ;
    assert((w >> 16u64) as u8 == vector) by (bit_vector)
        requires
            (w >> 16u64) & 0xff == x,
            x == vector as u64,
    ;
    assert(((w >> 5u64) & 0xf) as u8 == insn_len) by (bit_vector)
        requires
            (w >> 5u64) & 0xf == l,
            l == insn_len as u64,
    ;
}

/// A delivery reads back from its TLFS pending interruption.
pub proof fn lemma_redo_round_trip(redo: Option<Injection>)
    requires
        redo_wf(redo),
    ensures
        delivery(interruption(redo)) == redo,
{
    match redo {
        None => assert(0u64 & 1 == 0) by (bit_vector),
        Some(Injection::Interrupt { vector }) => lemma_event_bits(0, vector, 0),
        Some(Injection::Nmi) => lemma_event_bits(2, 2, 0),
        Some(Injection::Exception { vector, error_code }) => {
            lemma_event_bits(3, vector, 0);
            if let Some(code) = error_code {
                let e = event_bits(3, vector, 0);
                let v = pending_bits(3, vector, error_code, 0);
                assert(v == e | 0x10u64 | ((code as u64) << 32u64));
                assert(v & 1 == 1 && (v >> 1u64) & 7 == 3 && v & 0x10 != 0 && (v >> 16u64) as u8
                    == vector && (v >> 32u64) as u32 == code) by (bit_vector)
                    requires
                        v == e | 0x10u64 | ((code as u64) << 32u64),
                        e & 1 == 1,
                        (e >> 1u64) & 7 == 3,
                        (e >> 16u64) as u8 == vector,
                        e < 0x100_0000,
                ;
            }
        },
        Some(Injection::Software { vector, insn_len, exception }) => {
            let kind: u64 = if !exception {
                4
            } else if vector == 1 {
                5
            } else {
                6
            };
            lemma_event_bits(kind, vector, insn_len);
        },
    }
}

/// What blocks events for a child's VP, in its record, comes from its view (T6): RFLAGS.IF, and the
/// interrupt state's shadow and NMI blocking (`blocking`).
pub proof fn lemma_blocking_held<B: ControlBlock>(rec: Record<B>, events: Set<Event>)
    ensures
        rec.block.guest().interruptibility() == blocking(rec.view(events).regs),
{
    let g = rec.block.guest();
    lemma_held(rec, events, name::INTERRUPT_STATE.0 as nat);
    lemma_held(rec, events, name::RFLAGS.0 as nat);
    let (shadow, nmi) = (g.shadow, g.nmi_blocked);
    assert(interrupt_state::INTERRUPT_SHADOW == 1 && interrupt_state::NMI_MASKED == 2)
        by (compute_only);
    let bits = interrupt_bits(shadow, nmi);
    assert((bits & 1 != 0) == shadow && (bits & 2 != 0) == nmi) by (bit_vector)
        requires
            bits == (if shadow {
                1u64
            } else {
                0u64
            }) | (if nmi {
                2u64
            } else {
                0u64
            }),
    ;
}

/// What hv plans a child's VP's next entry from, in its record, is in its view (T6): the
/// delivery to redo is its pending interruption, what blocks events comes from its RFLAGS and
/// interrupt state, its task priority, which holds asserted interrupts back and which the VMM's
/// interrupt window reads, is its CR8, and whether the entry delivers a debug exception first comes
/// from its pending debug exceptions and DR7 (`debug_of`).
pub proof fn lemma_plan_inputs<B: ControlBlock>(rec: Record<B>, events: Set<Event>)
    requires
        redo_wf(rec.redo),
    ensures
        rec.redo == delivery(
            reg_value(rec.view(events).regs, name::PENDING_INTERRUPTION.0 as nat) as u64,
        ),
        rec.block.guest().interruptibility() == blocking(rec.view(events).regs),
        rec.cr8 as int == reg_value(rec.view(events).regs, name::CR8.0 as nat),
        debug_pending(rec.block.guest().reg(Reg::PendingDebug), rec.block.guest().reg(Reg::Dr7))
            == debug_of(rec.view(events).regs),
{
    lemma_held(rec, events, name::PENDING_INTERRUPTION.0 as nat);
    lemma_held(rec, events, name::CR8.0 as nat);
    lemma_held(rec, events, name::PENDING_DEBUG_EXCEPTION.0 as nat);
    lemma_held(rec, events, name::DR7.0 as nat);
    lemma_redo_round_trip(rec.redo);
    lemma_blocking_held(rec, events);
}

/// Two records whose views hold the same registers give hv the same inputs for their next
/// entries' plans (T6): the same delivery to redo, the same blocking, the same task priority, and
/// the same answer to whether a debug exception goes first.
pub proof fn lemma_same_plan<B: ControlBlock>(
    rec1: Record<B>,
    events1: Set<Event>,
    rec2: Record<B>,
    events2: Set<Event>,
)
    requires
        redo_wf(rec1.redo),
        redo_wf(rec2.redo),
        rec1.view(events1).regs == rec2.view(events2).regs,
    ensures
        rec1.redo == rec2.redo,
        rec1.block.guest().interruptibility() == rec2.block.guest().interruptibility(),
        rec1.cr8 == rec2.cr8,
        debug_pending(rec1.block.guest().reg(Reg::PendingDebug), rec1.block.guest().reg(Reg::Dr7))
            == debug_pending(
            rec2.block.guest().reg(Reg::PendingDebug),
            rec2.block.guest().reg(Reg::Dr7),
        ),
{
    lemma_plan_inputs(rec1, events1);
    lemma_plan_inputs(rec2, events2);
}

/// Every register of guest state `g` fits its width (`Reg::fits`), as `ControlBlock::set_reg`
/// requires of what it writes.
pub open spec fn fits_all(g: Guest) -> bool {
    forall|q: Reg| q.wf() ==> #[trigger] q.fits(g.reg(q))
}

/// The value of register `r` in the control block of a child's VP whose model registers are
/// `regs`, on a backend that keeps the bits `fixed` set, where hv keeps the block as `hv_owned`
/// says and IA32_DEBUGCTL at 0, as the backend's entry checks read it: CR0 and CR4 as the child
/// runs with them, the segment and table registers' fields from their TLFS values, and each other
/// register its TLFS value.
pub open spec fn block_reg(regs: Regs, r: Reg, fixed: Fixed) -> u64 {
    let segment = |s| reg_value(regs, segment_name(s)) as u128;
    let gdtr = reg_value(regs, name::GDTR.0 as nat) as u128;
    let idtr = reg_value(regs, name::IDTR.0 as nat) as u128;
    match r {
        Reg::Cr0 => cr0_run(reg_value(regs, name::CR0.0 as nat), fixed) as u64,
        Reg::Cr4 => cr4_run(reg_value(regs, name::CR4.0 as nat), fixed) as u64,
        Reg::DebugCtl => 0,
        Reg::Base(s) => segment(s) as u64,
        Reg::Limit(s) => (segment(s) >> 64u128) as u32 as u64,
        Reg::Selector(s) => (segment(s) >> 96u128) as u16 as u64,
        Reg::Attributes(s) => (segment(s) >> 112u128) as u16 as u64,
        Reg::GdtrBase => (gdtr >> 64u128) as u64,
        Reg::GdtrLimit => (gdtr >> 48u128) as u16 as u64,
        Reg::IdtrBase => (idtr >> 64u128) as u64,
        Reg::IdtrLimit => (idtr >> 48u128) as u16 as u64,
        _ => reg_value(regs, name_of(Loc::Block(r))) as u64,
    }
}

/// A segment register's fields read back from its TLFS value, where they fit.
proof fn lemma_segment_fields(base: u64, limit: u64, selector: u64, attributes: u64)
    requires
        limit <= 0xffff_ffff,
        selector <= 0xffff,
        attributes <= 0xffff,
    ensures
        segment_bits(base, limit, selector, attributes) as u64 == base,
        (segment_bits(base, limit, selector, attributes) >> 64u128) as u32 as u64 == limit,
        (segment_bits(base, limit, selector, attributes) >> 96u128) as u16 as u64 == selector,
        (segment_bits(base, limit, selector, attributes) >> 112u128) as u16 as u64 == attributes,
{
    let v = segment_bits(base, limit, selector, attributes);
    assert(v as u64 == base && (v >> 64u128) as u32 as u64 == limit && (v >> 96u128) as u16 as u64
        == selector && (v >> 112u128) as u16 as u64 == attributes) by (bit_vector)
        requires
            v == (base as u128) | ((limit as u128) << 64u128) | ((selector as u128) << 96u128) | ((
            attributes as u128) << 112u128),
            limit <= 0xffff_ffff,
            selector <= 0xffff,
            attributes <= 0xffff,
    ;
}

/// A table register's fields read back from its TLFS value, where its limit fits.
proof fn lemma_table_fields(base: u64, limit: u64)
    requires
        limit <= 0xffff,
    ensures
        (table_bits(base, limit) >> 64u128) as u64 == base,
        (table_bits(base, limit) >> 48u128) as u16 as u64 == limit,
{
    let v = table_bits(base, limit);
    assert((v >> 64u128) as u64 == base && (v >> 48u128) as u16 as u64 == limit) by (bit_vector)
        requires
            v == ((limit as u128) << 48u128) | ((base as u128) << 64u128),
            limit <= 0xffff,
    ;
}

/// The control block of a child's VP holds the registers that its view gives it (`block_reg`),
/// where hv keeps the block as `hv_owned` says, with IA32_DEBUGCTL at 0, and every register fits:
/// so the backend's entry checks read a function of the view (T7, T8).
pub proof fn lemma_block_regs<B: ControlBlock>(rec: Record<B>, events: Set<Event>, r: Reg)
    requires
        hv_owned(rec),
        rec.block.guest().reg(Reg::DebugCtl) == 0,
        fits_all(rec.block.guest()),
        r.wf(),
    ensures
        rec.block.guest().reg(r) == block_reg(rec.view(events).regs, r, B::spec_fixed()),
{
    let g = rec.block.guest();
    let regs = rec.view(events).regs;
    match r {
        Reg::Cr0 => {
            lemma_held(rec, events, name::CR0.0 as nat);
        },
        Reg::Cr4 => {
            lemma_held(rec, events, name::CR4.0 as nat);
            let (cr4, f4) = (g.reg(Reg::Cr4), B::spec_fixed().cr4);
            B::lemma_fixed();
            assert(OWNED_CR4 == 0x1_0388_6000) by (compute_only);
            assert((((cr4 & !0x1_0388_6000u64) | (0u64 & 0x1_0388_6000u64)) & !0x1_0388_6000u64)
                | f4 == cr4) by (bit_vector)
                requires
                    cr4 & 0x1_0388_6000u64 == f4,
                    f4 & !0x2000u64 == 0,
            ;
        },
        Reg::DebugCtl => {},
        Reg::Base(s) | Reg::Limit(s) | Reg::Selector(s) | Reg::Attributes(s) => {
            lemma_held(rec, events, segment_name(s));
            assert(loc(segment_name(s)) == Loc::Segment(s)) by {
                super::view::lemma_segment_name(s);
            }
            assert(Reg::Limit(s).fits(g.reg(Reg::Limit(s))));
            assert(Reg::Selector(s).fits(g.reg(Reg::Selector(s))));
            assert(Reg::Attributes(s).fits(g.reg(Reg::Attributes(s))));
            lemma_segment_fields(
                g.reg(Reg::Base(s)),
                g.reg(Reg::Limit(s)),
                g.reg(Reg::Selector(s)),
                g.reg(Reg::Attributes(s)),
            );
        },
        Reg::GdtrBase | Reg::GdtrLimit => {
            lemma_held(rec, events, name::GDTR.0 as nat);
            assert(Reg::GdtrLimit.fits(g.reg(Reg::GdtrLimit)));
            lemma_table_fields(g.reg(Reg::GdtrBase), g.reg(Reg::GdtrLimit));
        },
        Reg::IdtrBase | Reg::IdtrLimit => {
            lemma_held(rec, events, name::IDTR.0 as nat);
            assert(Reg::IdtrLimit.fits(g.reg(Reg::IdtrLimit)));
            lemma_table_fields(g.reg(Reg::IdtrBase), g.reg(Reg::IdtrLimit));
        },
        _ => {
            assert(plain(r));
            lemma_held(rec, events, name_of(Loc::Block(r)));
            assert(loc(name_of(Loc::Block(r))) == Loc::Block(r));
        },
    }
}

} // verus!
