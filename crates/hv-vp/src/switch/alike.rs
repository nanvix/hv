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
//! the view as well (`record::proofs::lemma_state_of`), as DispatchVp's acceptance needs (T7, T8).

use vstd::prelude::*;

use hv_abi_verus::register::interrupt_state;
use hv_abi_verus::register::register_name as name;
use hv_hwspec::regs::Reg as HwReg;
use hv_spec::abi::reg_value;
use hv_spec::prim::Regs;
use hv_spec::state::Event;
use hv_virt::block::ControlBlock;
use hv_virt::event::spec::{debug_pending, len_fits};
use hv_virt::event::{Injection, Interruptibility};
use hv_virt::guest::Reg;

use super::spec::reachable;
use super::view::{lemma_held, lemma_loaded, loaded, modeled};
use crate::record::Record;
use crate::record::spec::determined;
use crate::vps::regs::spec::{delivery, event_bits, interrupt_bits, interruption, pending_bits};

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
        determined(rec1.block.guest(), B::spec_fixed()),
        determined(rec2.block.guest(), B::spec_fixed()),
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
/// length fits the interruption's 4 bits, as an instruction's length does (hv-virt's
/// `len_fits`). Every record's does (`Record::wf`).
pub open spec fn redo_wf(redo: Option<Injection>) -> bool {
    len_fits(redo)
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
        rec.wf(),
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
        rec1.wf(),
        rec2.wf(),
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

} // verus!
