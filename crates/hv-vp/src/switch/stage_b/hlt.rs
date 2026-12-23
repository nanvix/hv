// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's HLT, which hv completes before it decides the halt (`child::halt_exit`), leaves
//! the VP's model as hv-spec's `exit::saved` says (T7). hv completes the HLT as it completes every
//! instruction that it emulates (`root::complete`), which is hv-spec's `abi::past_vmcall` of the
//! record's view (`lemma_completed_held`), and the completion reads and writes none of the
//! vLAPIC's registers, which `Record::view_b` writes over the view (`lemma_past_written`). So the
//! model's halted VP (`exit::hlt_vp`) is the record's once hv completed the HLT (`lemma_hlt_saved`),
//! and hv's halt decision, which reads that record (`switch::halt::lemma_halt_b`), is the model's
//! (`lemma_hlt_decision`). The delivery that the exit cut short, which `exit::saved` puts back as
//! the VP's pending interruption, is the record's delivery to redo (`switch::exited::cut_held`),
//! and `halted` ties these lemmas to the run (#2231).

use vstd::arithmetic::power2::{lemma_pow2_adds, lemma2_to64, lemma2_to64_rest, pow2};
use vstd::prelude::*;

use hv_abi_verus::register::interrupt_state;
use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::mode::apic_wf;
use hv_spec::abi::apic::{apic_names, apic_of, lapic_of, vlapic_names, written_regs};
use hv_spec::abi::xsave::XSAVE_REST;
use hv_spec::abi::{DEBUGCTL, U64_RANGE, field, long_mode, past_vmcall, reg, reg_value};
use hv_spec::exit::{self as model, Exit, ExitInfo};
use hv_spec::prim::{CpuId, Regs};
use hv_spec::state::{Activity, Event, State, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Reg, Segment};
use hv_virt::reflect::RFLAGS_RF;

use crate::apic::halt::spec::decision;
use crate::apic::history::LocalView;
use crate::apic::plan::spec::tied_view;
use crate::record::Record;
use crate::root::spec::{advance, completed};
use crate::switch::exited::cut_held;
use crate::switch::halt::{lemma_halt_b, model_halt, waiting};
use crate::switch::handled::lemma_completed;
use crate::vps::regs::proofs::lemma_loc;
use crate::vps::regs::spec::{held, interrupt_bits, names, segment_bits};

verus! {

/// Record `after` is `before` once hv completed the instruction, `len` bytes long, that the VP
/// exited on (`root::complete`), and nothing else.
pub open spec fn completes<B: ControlBlock>(before: Record<B>, after: Record<B>, len: u8) -> bool {
    &&& after == Record { block: after.block, ..before }
    &&& after.block.guest() == completed(before.block.guest(), len)
}

/// IA32_EFER and DEBUGCTL, the model's own, name none of the vLAPIC's registers, as no name below
/// 80000H does.
proof fn lemma_outside(n: nat)
    requires
        n < 0x8_0000 || n == name::EFER.0 || n == DEBUGCTL,
    ensures
        !vlapic_names().contains(n),
        !apic_names().contains(n),
{
    broadcast use vstd::set_lib::range_set_properties;

}

/// The bits of IA32_EFER, RFLAGS, and the pending debug exceptions that hv's completion reads and
/// writes, as hv-spec's fields have them: IA32_EFER.LMA (bit 10), RFLAGS.TF (bit 8) and RF (bit
/// 16), and the breakpoints met (bits 3:0) with single step (bit 4).
proof fn lemma_bits(efer: u64, flags: u64, pending: u64)
    ensures
        (field(efer as nat, 10, 2) == 1) == (efer & 0x400 != 0),
        (field(flags as nat, 8, 2) == 1) == (flags & 0x100 != 0),
        (flags & !RFLAGS_RF) as int == flags - field(flags as nat, 16, 2) * pow2(16),
        (pending & 0xf) as int == field(pending as nat, 0, 16),
        ((pending & 0xf) | 0u64) as int == field(pending as nat, 0, 16),
        ((pending & 0xf) | 0x10u64) as int == field(pending as nat, 0, 16) + 0x10,
{
    lemma2_to64();
    assert(RFLAGS_RF == 0x1_0000) by (compute_only);
    assert(((efer / 0x400) % 2 == 1) == (efer & 0x400 != 0)) by (bit_vector);
    assert(((flags / 0x100) % 2 == 1) == (flags & 0x100 != 0)) by (bit_vector);
    assert(pending & 0xf == pending % 16 && (pending & 0xf) | 0x10u64 == add(pending % 16, 0x10)
        && (pending & 0xf) | 0u64 == pending & 0xf) by (bit_vector);
    assert(add(pending % 16, 0x10) == pending % 16 + 0x10);
    if flags & 0x1_0000 != 0 {
        assert(flags & !0x1_0000u64 == sub(flags, 0x1_0000) && flags >= 0x1_0000 && (flags
            / 0x1_0000) % 2 == 1) by (bit_vector)
            requires
                flags & 0x1_0000 != 0,
        ;
        assert(sub(flags, 0x1_0000) == flags - 0x1_0000);
    } else {
        assert(flags & !0x1_0000u64 == flags && (flags / 0x1_0000) % 2 == 0) by (bit_vector)
            requires
                flags & 0x1_0000 == 0,
        ;
    }
}

/// CS.L, bit 13 of CS's attributes, is bit 125 of its TLFS value, where its fields fit.
proof fn lemma_cs_long(base: u64, limit: u64, selector: u64, attributes: u64)
    requires
        limit <= 0xffff_ffff,
        selector <= 0xffff,
        attributes <= 0xffff,
    ensures
        (field(segment_bits(base, limit, selector, attributes) as nat, 125, 2) == 1) == (attributes
            & 0x2000 != 0),
{
    let v = segment_bits(base, limit, selector, attributes);
    lemma2_to64();
    lemma2_to64_rest();
    lemma_pow2_adds(64, 61);
    assert(pow2(64) * pow2(61) == 0x2000_0000_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
        requires
            pow2(64) == 0x1_0000_0000_0000_0000,
            pow2(61) == 0x2000_0000_0000_0000,
    ;
    assert(((v / 0x2000_0000_0000_0000_0000_0000_0000_0000u128) % 2 == 1) == (attributes & 0x2000
        != 0)) by (bit_vector)
        requires
            v == (base as u128) | ((limit as u128) << 64u128) | ((selector as u128) << 96u128) | ((
            attributes as u128) << 112u128),
            limit <= 0xffff_ffff,
            selector <= 0xffff,
            attributes <= 0xffff,
    ;
}

/// The registers that record `rec` holds are in 64-bit mode, by hv-spec's IA32_EFER.LMA and CS.L
/// (`abi::long_mode`), exactly when its guest is, by hv's (`root::spec::long_mode`).
pub proof fn lemma_long_mode_held<B: ControlBlock>(rec: Record<B>)
    ensures
        long_mode(held(rec, rec.limits.features)) == crate::root::spec::long_mode(
            rec.block.guest(),
        ),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (g, cs) = (rec.block.guest(), Segment::Cs);
    assert(names().contains(name::EFER.0 as nat) && names().contains(name::CS.0 as nat));
    rec.block.lemma_regs_fit();
    assert(Reg::Limit(cs).fits(g.reg(Reg::Limit(cs))));
    assert(Reg::Selector(cs).fits(g.reg(Reg::Selector(cs))));
    assert(Reg::Attributes(cs).fits(g.reg(Reg::Attributes(cs))));
    lemma_cs_long(
        g.reg(Reg::Base(cs)),
        g.reg(Reg::Limit(cs)),
        g.reg(Reg::Selector(cs)),
        g.reg(Reg::Attributes(cs)),
    );
    lemma_bits(g.reg(Reg::Efer), g.reg(Reg::Rflags), g.reg(Reg::PendingDebug));
}

/// hv's RIP past an instruction of `len` bytes (`root::spec::advance`) wraps as hv-spec's
/// `past_vmcall` has it: at 2^64 in 64-bit mode, and at 2^32 outside it.
proof fn lemma_advance(rip: u64, len: u8, long: bool)
    ensures
        advance(rip, len, long) as int == (rip as int + len as int) % (if long {
            U64_RANGE
        } else {
            0x1_0000_0000
        }) as int,
{
    let s = (rip as u128 + len as u128) as u128;
    assert(s as int == rip as int + len as int);
    assert((s as u64) as u128 == s % 0x1_0000_0000_0000_0000u128 && ((s as u64)
        & 0xffff_ffffu64) as u128 == s % 0x1_0000_0000u128) by (bit_vector);
}

/// The interrupt state without the interrupt shadow is hv-spec's `past_vmcall`'s: bit 0 clear.
proof fn lemma_unshadowed(shadow: bool, nmi: bool)
    ensures
        interrupt_bits(false, nmi) as int == interrupt_bits(shadow, nmi) as int - field(
            interrupt_bits(shadow, nmi) as nat,
            0,
            2,
        ),
{
    lemma2_to64();
    assert(interrupt_state::INTERRUPT_SHADOW == 1 && interrupt_state::NMI_MASKED == 2)
        by (compute_only);
    assert(0u64 | 0u64 == 0 && 0u64 | 2u64 == 2 && 1u64 | 0u64 == 1 && 1u64 | 2u64 == 3)
        by (bit_vector);
}

/// The registers that record `after` holds once hv completed its VP's instruction, `len` bytes
/// long, from `before` (`completes`), are hv-spec's `abi::past_vmcall` of `before`'s: RIP past the
/// instruction, no interrupt shadow, RFLAGS.RF clear, and the single step pending, which the
/// model's IA32_DEBUGCTL, outside the record's names, leaves to RFLAGS.TF, as hv's does at 0, as a
/// child's always is (`record::spec::determined`).
pub proof fn lemma_completed_held<B: ControlBlock>(before: Record<B>, after: Record<B>, len: u8)
    requires
        completes(before, after, len),
        before.block.guest().reg(Reg::DebugCtl) == 0,
    ensures
        held(after, after.limits.features) == past_vmcall(
            held(before, before.limits.features),
            len as nat,
        ),
{
    lemma_completed_from(before, after, before.block.guest(), len);
}

/// `lemma_completed_held`, where hv completes the instruction from guest `g0`, which reads as
/// `before`'s guest does, register by register, and has its other state: as from `before`'s guest
/// with IA32_DEBUGCTL set to the 0 that it holds (`child::write_debugctl`).
pub proof fn lemma_completed_from<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    g0: Guest,
    len: u8,
)
    requires
        after == (Record { block: after.block, ..before }),
        after.block.guest() == completed(g0, len),
        g0 == (Guest { regs: g0.regs, ..before.block.guest() }),
        forall|r: Reg| #[trigger] g0.reg(r) == before.block.guest().reg(r),
        before.block.guest().reg(Reg::DebugCtl) == 0,
    ensures
        held(after, after.limits.features) == past_vmcall(
            held(before, before.limits.features),
            len as nat,
        ),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (g, f) = (before.block.guest(), before.limits.features);
    let regs = held(before, f);
    let (rip, rflags, state, pending) = (
        name::RIP.0 as nat,
        name::RFLAGS.0 as nat,
        name::INTERRUPT_STATE.0 as nat,
        name::PENDING_DEBUG_EXCEPTION.0 as nat,
    );
    let origin = name::PENDING_INTERRUPTION_ORIGIN.0 as nat;
    assert(names().contains(rip) && names().contains(rflags) && names().contains(state)
        && names().contains(pending));
    assert(!names().contains(DEBUGCTL));
    lemma_long_mode_held(before);
    lemma_bits(g.reg(Reg::Efer), g.reg(Reg::Rflags), g.reg(Reg::PendingDebug));
    lemma_advance(g.reg(Reg::Rip), len, crate::root::spec::long_mode(g));
    lemma_unshadowed(g.shadow, g.nmi_blocked);
    let (c, cs) = (completed(g, len), Segment::Cs);
    assert(g0.reg(Reg::Rip) == g.reg(Reg::Rip) && g0.reg(Reg::Efer) == g.reg(Reg::Efer) && g0.reg(
        Reg::Attributes(cs),
    ) == g.reg(Reg::Attributes(cs)) && g0.reg(Reg::Rflags) == g.reg(Reg::Rflags) && g0.reg(
        Reg::DebugCtl,
    ) == g.reg(Reg::DebugCtl) && g0.reg(Reg::PendingDebug) == g.reg(Reg::PendingDebug));
    assert forall|r: Reg| #[trigger] after.block.guest().reg(r) == c.reg(r) by {
        assert(g0.reg(r) == g.reg(r));
    }
    assert forall|n: nat|
        #![trigger names().contains(n)]
        names().contains(n) && n != rip && n != rflags && n != state && n != pending implies held(
        after,
        f,
    )[n] == regs[n] by {
        if n != XSAVE_REST && n != origin {
            lemma_loc(n);
        }
    }
    let (h, p) = (held(after, f), past_vmcall(regs, len as nat));
    lemma2_to64();
    assert(0u64 & 2u64 == 0) by (bit_vector);
    assert(reg_value(regs, DEBUGCTL) == 0);
    assert(field(0, 1, 2) == 0);
    assert(h.dom() =~= p.dom());
    assert(h[rip] == p[rip]);
    assert(h[rflags] == p[rflags]);
    assert(h[state] == p[state]);
    assert(h[pending] == p[pending]);
    assert(h =~= p);
}

/// hv-spec's `past_vmcall` reads and writes none of the vLAPIC's registers, so it commutes with
/// `Record::view_b`'s writes of APIC side `apic` over registers `regs`.
pub proof fn lemma_past_written(regs: Regs, apic: LocalView, len: nat)
    ensures
        ({
            let id = reg(name::INITIAL_APIC_ID);
            let x = apic.apic.x2apic_id as int;
            written_regs(
                past_vmcall(regs, len),
                apic.apic,
                apic.base,
                apic.deadline,
                apic.count,
            ).insert(id, x) == past_vmcall(
                written_regs(regs, apic.apic, apic.base, apic.deadline, apic.count).insert(id, x),
                len,
            )
        }),
{
    let w = written_regs(regs, apic.apic, apic.base, apic.deadline, apic.count).insert(
        reg(name::INITIAL_APIC_ID),
        apic.apic.x2apic_id as int,
    );
    lemma_outside(name::RIP.0 as nat);
    lemma_outside(name::RFLAGS.0 as nat);
    lemma_outside(name::INTERRUPT_STATE.0 as nat);
    lemma_outside(name::PENDING_DEBUG_EXCEPTION.0 as nat);
    lemma_outside(name::CS.0 as nat);
    lemma_outside(name::EFER.0 as nat);
    lemma_outside(DEBUGCTL);
    assert(reg_value(w, name::RIP.0 as nat) == reg_value(regs, name::RIP.0 as nat));
    assert(reg_value(w, name::RFLAGS.0 as nat) == reg_value(regs, name::RFLAGS.0 as nat));
    assert(reg_value(w, name::INTERRUPT_STATE.0 as nat) == reg_value(
        regs,
        name::INTERRUPT_STATE.0 as nat,
    ));
    assert(reg_value(w, name::PENDING_DEBUG_EXCEPTION.0 as nat) == reg_value(
        regs,
        name::PENDING_DEBUG_EXCEPTION.0 as nat,
    ));
    assert(reg_value(w, name::CS.0 as nat) == reg_value(regs, name::CS.0 as nat));
    assert(reg_value(w, name::EFER.0 as nat) == reg_value(regs, name::EFER.0 as nat));
    assert(reg_value(w, DEBUGCTL) == reg_value(regs, DEBUGCTL));
    assert(long_mode(w) == long_mode(regs));
    assert(written_regs(
        past_vmcall(regs, len),
        apic.apic,
        apic.base,
        apic.deadline,
        apic.count,
    ).insert(reg(name::INITIAL_APIC_ID), apic.apic.x2apic_id as int) =~= past_vmcall(w, len));
}

/// A stage B VP's HLT, `len` bytes long, which hv completes from record `before` to `after`
/// (`completes`), with IA32_DEBUGCTL at 0, leaves the VP's model (`Record::view_b`) with APIC side
/// `apic` and the PIC's vector `pic` as hv-spec saves it (`exit::saved`), for an exit `info` of
/// that length whose cut-short delivery, if any, `before` holds (`switch::exited::cut_held`).
pub proof fn lemma_hlt_saved<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    len: u8,
    apic: LocalView,
    pic: Option<u8>,
    info: ExitInfo,
)
    requires
        completes(before, after, len),
        before.block.guest().reg(Reg::DebugCtl) == 0,
        info.instruction_length == len as nat,
        cut_held(held(before, before.limits.features), info),
    ensures
        ({
            let b = before.view_b(apic, pic);
            after.view_b(apic, pic) == Vp { regs: model::saved(Exit::Hlt, b.regs, info), ..b }
        }),
{
    lemma_completed(before, after, len, info, apic, pic);
    reveal(model::saved);
}

/// hv's halt decision for a stage B VP whose HLT, `len` bytes long, it completed from record
/// `before` to `after`, in state `s` whose VP on CPU `cpu` the model holds as `before` with APIC
/// side `apic` and the PIC's vector `pic`, but for its run and its VMM's window request, is
/// hv-spec's: the model's decision for the VP that it halts once it saved it (`exit::hlt_vp`), as
/// the model's HLT step reads it.
pub proof fn lemma_hlt_decision<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    before: Record<B>,
    after: Record<B>,
    len: u8,
    apic: LocalView,
    pic: Option<u8>,
    info: ExitInfo,
)
    requires
        completes(before, after, len),
        before.block.guest().reg(Reg::DebugCtl) == 0,
        info.instruction_length == len as nat,
        cut_held(held(before, before.limits.features), info),
        tied_view(apic),
        apic_wf(apic.apic),
        pic matches Some(v) ==> 16 <= v,
        ({
            let vp = s.vp(s.running(cpu));
            vp == Vp { run: vp.run, window: vp.window, ..before.view_b(apic, pic) }
        }),
    ensures
        model_halt(
            decision(Activity::Halted, apic, waiting(after, s.vp(s.running(cpu)).window), pic),
        ) == model::halt_decision(model::hlt_vp(s, cpu, info)),
{
    let vp = s.vp(s.running(cpu));
    lemma_hlt_saved(before, after, len, apic, pic, info);
    lemma_halt_b(after, apic, Activity::Halted, pic, vp.window);
    let h = Vp { activity: Activity::Halted, window: vp.window, ..after.view_b(apic, pic) };
    let a = model::hlt_vp(s, cpu, info);
    assert(a == Vp { run: vp.run, ..h });
    assert(apic_of(a) == apic_of(h));
    assert(lapic_of(a) == lapic_of(h));
    assert forall|e: Event|
        #![trigger model::delivers(true, a, e)]
        model::delivers(true, a, e) == model::delivers(true, h, e) by {}
    reveal(model::halt_decision);
}

} // verus!
