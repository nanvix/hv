// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's access to a control register that exits, which hv-vp's `child::cr_access` handles,
//! gives the registers that hv-spec's `exit::handled::cr::cr_effect` gives (#2232), over the
//! registers that the VP's record holds (`vps::regs::spec::held`), and, but for CR8's, over its
//! stage B model (`Record::view_b`), under `serves`'s premises, as `switch::handled`'s lemmas state
//! them:
//! - `lemma_cr8_read`: a MOV from CR8 writes the record's task priority to its general register
//!   and completes;
//! - `lemma_cr8_written`: a MOV to CR8 of a value below 16 sets the task priority and completes;
//! - `lemma_cr0_written`: a MOV to CR0 where the processor doesn't fault completes, and then sets
//!   CR0, which the child reads through its shadow, and IA32_EFER (`child::spec::write_cr0`), as
//!   `cr_effect`'s `cr0_written`;
//! - `lemma_cr4_written`: a MOV to CR4 where the processor doesn't fault completes, and then sets
//!   CR4, which the child reads through its shadow (`child::spec::write_cr4`), as `cr_effect`'s
//!   `cr4_written`;
//! - `lemma_cr_refused`: the accesses that hv refuses with #GP(0), as `raised`: a MOV to CR8 of a
//!   value of 16 or more, and to CR0 or CR4 where the processor faults, for CR4 without the
//!   features that hv hides (hv-spec's `child_cr4_features`);
//! - `lemma_cr_vmm`: the accesses that hv leaves to the VMM keep the registers, as `redo` does.
//!
//! hv decides a MOV to CR0 or CR4 from CR0 and CR4 as the child runs with them, and hv-spec from
//! them as the child reads them, through their shadows. Under `record::spec::determined`'s ties
//! between the two, the bits that `mov_to_cr0_faults` and `mov_to_cr4_faults` read agree
//! (`lemma_state`). A stage B VP's accesses to CR8 are its vLAPIC's (hv-spec's `Exit::Apic`), so
//! CR8's lemmas hold over the record's registers alone. For those accesses, `lemma_cr8_answered`
//! ties hv's answer to a MOV from CR8 to hv-spec's `exit::cr8_read`, and `lemma_cr8_source` a MOV
//! to CR8's operand to `exit::cr8_source`, over the stage B model too. The lemmas take the records
//! that hv's handler goes through (`child::cr_served`), which `switch::effected` gives them.

use vstd::arithmetic::power2::{lemma_pow2_adds, lemma2_to64, lemma2_to64_rest, pow2};
use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::bits::bit;
use hv_hwspec::cr::{cr0_after_mov, efer_after_mov_to_cr0, mov_to_cr0_faults, mov_to_cr4_faults};
use hv_spec::abi::apic::{apic_names, vlapic_names};
use hv_spec::abi::xsave::XSAVE_REST;
use hv_spec::abi::{field, long_mode, reg_value};
use hv_spec::exit::ExitInfo as Report;
use hv_spec::exit::handled::cr as model;
use hv_spec::exit::handled::cr::{child_cr4_features, cr_effect};
use hv_spec::exit::{cr8_gpr, cr8_read, cr8_source};
use hv_spec::prim::Regs;
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::exit::CrOp;
use hv_virt::exit::spec::cr_reported;
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{CHILD_CR0, CHILD_MCE, Fixed, Reg, Segment};
use hv_virt::reflect::RFLAGS_RF;

use crate::apic::history::LocalView;
use crate::child::spec as child;
use crate::exits::{OWNED_CR0, OWNED_CR4};
use crate::record::Record;
use crate::record::spec::{child_exits, determined};
use crate::root::spec as root;
use crate::switch::exited::cut_held;
use crate::switch::handled::{lemma_completed, lemma_cut_held_b, lemma_raised, lemma_redo};
use crate::switch::msr_exit::lemma_side_insert;
use crate::switch::stage_b::hlt::{
    completes, lemma_completed_held, lemma_cs_long, lemma_long_mode_held,
};
use crate::switch::stage_b::lemma_view_b_regs;
use crate::vps::regs::proofs::lemma_loc;
use crate::vps::regs::spec::{held, names, segment_bits};

verus! {

/// The premises of this module's lemmas, for record `rec` of a child's VP, its access `op` to
/// control register `cr`, `len` bytes long, and exit `m`: the record's guest is as hv keeps a
/// child's (`record::spec::determined` and `child_exits`), `m` reports the access (hv-virt's `cr_reported`) and
/// its length, the record's registers hold the delivery that the exit cut short (`cut_held`), and a
/// MOV's general register is one of the 16.
pub open spec fn serves<B: ControlBlock>(
    rec: Record<B>,
    m: Report,
    cr: u8,
    op: CrOp,
    len: u8,
) -> bool {
    let g = rec.block.guest();
    &&& determined(g, B::spec_fixed())
    &&& child_exits(g)
    &&& cr_reported(m, cr, op)
    &&& m.instruction_length == len as nat
    &&& cut_held(held(rec, rec.limits.features), m)
    &&& op matches CrOp::Write { gpr } ==> gpr < 16
    &&& op matches CrOp::Read { gpr } ==> gpr < 16
}

/// Registers `regs` read as guest `g` has them where `cr_effect` reads them, for a MOV with general
/// register `n`: the register, 64-bit mode, CR0 and CR4 as the child reads them (`Owned::visible`),
/// CR3, IA32_EFER, CS.L, and the type in bits 3:0 of TR's attributes.
spec fn agrees(regs: Regs, g: Guest, n: u8) -> bool {
    let (cs, tr) = (Segment::Cs, Segment::Tr);
    &&& reg_value(regs, model::gpr(n as nat)) == g.reg(Reg::Gpr(n)) as int
    &&& long_mode(regs) == root::long_mode(g)
    &&& reg_value(regs, name::CR0.0 as nat) == g.cr0_owned.visible(g.reg(Reg::Cr0)) as int
    &&& reg_value(regs, name::CR4.0 as nat) == g.cr4_owned.visible(g.reg(Reg::Cr4)) as int
    &&& reg_value(regs, name::CR3.0 as nat) == g.reg(Reg::Cr3) as int
    &&& reg_value(regs, name::EFER.0 as nat) == g.reg(Reg::Efer) as int
    &&& (field(reg_value(regs, name::CS.0 as nat) as nat, 125, 2) == 1) == (g.reg(
        Reg::Attributes(cs),
    ) & 0x2000 != 0)
    &&& field(reg_value(regs, name::TR.0 as nat) as nat, 112, 16) == (g.reg(Reg::Attributes(tr))
        & 0xf) as nat
}

/// The type in bits 3:0 of a segment's attributes is bits 115:112 of its TLFS value, where its
/// fields fit.
proof fn lemma_tr(base: u64, limit: u64, selector: u64, attributes: u64)
    requires
        limit <= 0xffff_ffff,
        selector <= 0xffff,
        attributes <= 0xffff,
    ensures
        field(segment_bits(base, limit, selector, attributes) as nat, 112, 16) == (attributes
            & 0xf) as nat,
{
    let v = segment_bits(base, limit, selector, attributes);
    lemma2_to64();
    lemma2_to64_rest();
    lemma_pow2_adds(64, 48);
    assert(pow2(64) * pow2(48) == 0x1_0000_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
        requires
            pow2(64) == 0x1_0000_0000_0000_0000,
            pow2(48) == 0x1_0000_0000_0000,
    ;
    assert((v / 0x1_0000_0000_0000_0000_0000_0000_0000u128) % 16 == (attributes & 0xf) as u128)
        by (bit_vector)
        requires
            v == (base as u128) | ((limit as u128) << 64u128) | ((selector as u128) << 96u128) | ((
            attributes as u128) << 112u128),
            limit <= 0xffff_ffff,
            selector <= 0xffff,
            attributes <= 0xffff,
    ;
}

/// The registers that record `rec` holds read as its guest has them where `cr_effect` reads them,
/// for a MOV with general register `n` (`agrees`).
proof fn lemma_agrees_held<B: ControlBlock>(rec: Record<B>, n: u8)
    requires
        n < 16,
    ensures
        agrees(held(rec, rec.limits.features), rec.block.guest(), n),
{
    broadcast use vstd::set_lib::range_set_properties;

    let g = rec.block.guest();
    let (cs, tr) = (Segment::Cs, Segment::Tr);
    assert(names().contains(model::gpr(n as nat)) && names().contains(name::CR0.0 as nat)
        && names().contains(name::CR4.0 as nat) && names().contains(name::CR3.0 as nat)
        && names().contains(name::EFER.0 as nat) && names().contains(name::CS.0 as nat)
        && names().contains(name::TR.0 as nat));
    rec.block.lemma_regs_fit();
    assert(Reg::Limit(cs).fits(g.reg(Reg::Limit(cs))));
    assert(Reg::Selector(cs).fits(g.reg(Reg::Selector(cs))));
    assert(Reg::Attributes(cs).fits(g.reg(Reg::Attributes(cs))));
    assert(Reg::Limit(tr).fits(g.reg(Reg::Limit(tr))));
    assert(Reg::Selector(tr).fits(g.reg(Reg::Selector(tr))));
    assert(Reg::Attributes(tr).fits(g.reg(Reg::Attributes(tr))));
    lemma_cs_long(
        g.reg(Reg::Base(cs)),
        g.reg(Reg::Limit(cs)),
        g.reg(Reg::Selector(cs)),
        g.reg(Reg::Attributes(cs)),
    );
    lemma_tr(
        g.reg(Reg::Base(tr)),
        g.reg(Reg::Limit(tr)),
        g.reg(Reg::Selector(tr)),
        g.reg(Reg::Attributes(tr)),
    );
    lemma_long_mode_held(rec);
}

/// `lemma_agrees_held`, and the same of the record's stage B model with APIC side `l` and the PIC's
/// vector `pic`, whose vLAPIC's registers include none of these.
proof fn lemma_agrees_b<B: ControlBlock>(rec: Record<B>, l: LocalView, pic: Option<u8>, n: u8)
    requires
        n < 16,
    ensures
        agrees(held(rec, rec.limits.features), rec.block.guest(), n),
        agrees(rec.view_b(l, pic).regs, rec.block.guest(), n),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (w, regs) = (rec.view_b(l, pic), held(rec, rec.limits.features));
    let efer = name::EFER.0 as nat;
    lemma_agrees_held(rec, n);
    assert(rec.view(w.events).regs == regs);
    lemma_view_b_regs(rec, l, pic, model::gpr(n as nat));
    lemma_view_b_regs(rec, l, pic, name::CR0.0 as nat);
    lemma_view_b_regs(rec, l, pic, name::CR4.0 as nat);
    lemma_view_b_regs(rec, l, pic, name::CR3.0 as nat);
    lemma_view_b_regs(rec, l, pic, name::CS.0 as nat);
    lemma_view_b_regs(rec, l, pic, name::TR.0 as nat);
    assert(!vlapic_names().contains(efer) && !apic_names().contains(efer));
    assert(reg_value(w.regs, efer) == reg_value(regs, efer));
}

/// For registers `regs` that read as guest `g` has them (`agrees`), whose CR0 and CR4 are tied to
/// their shadows as `determined` ties a child's, on a backend that keeps the bits `fixed` set, a
/// MOV of `value` to CR0 or CR4 faults by hv-spec's state (`cr::cr_state`) exactly where it does by
/// hv's (`root::spec::cr_state`), and one to CR0 sets IA32_EFER alike: the bits that the processor
/// reads, CR0's WP (16) and PG and CR4's PAE (5), LA57 (12), PCIDE (17), and CET (23), agree, as hv
/// owns neither PG's actual bit nor any of the others but CET, which it keeps clear in both.
proof fn lemma_state(regs: Regs, g: Guest, n: u8, fixed: Fixed, value: u64)
    requires
        agrees(regs, g, n),
        determined(g, fixed),
        child_exits(g),
        fixed.cr0 & !0x20u64 == 0,
        fixed.cr4 & !0x2000u64 == 0,
    ensures
        mov_to_cr0_faults(model::cr_state(regs), value) == mov_to_cr0_faults(
            root::cr_state(g),
            value,
        ),
        efer_after_mov_to_cr0(model::cr_state(regs), value) == efer_after_mov_to_cr0(
            root::cr_state(g),
            value,
        ),
        mov_to_cr4_faults(child_cr4_features(), model::cr_state(regs), value) == mov_to_cr4_faults(
            child_cr4_features(),
            root::cr_state(g),
            value,
        ),
{
    let (s, t) = (model::cr_state(regs), root::cr_state(g));
    let (vis0, act0, vis4, act4) = (s.cr0, t.cr0, s.cr4, t.cr4);
    let (f0, f4, shadow) = (fixed.cr0, fixed.cr4, g.cr4_owned.shadow);
    assert(CHILD_CR0 == 0x6000_0000 && OWNED_CR4 == 0x1_0388_6040) by (compute_only);
    assert(CHILD_MCE == 0x40) by (compute_only);
    assert(1u64 << 5u64 == 0x20 && 1u64 << 12u64 == 0x1000 && 1u64 << 16u64 == 0x1_0000 && 1u64
        << 17u64 == 0x2_0000 && 1u64 << 23u64 == 0x80_0000 && 1u64 << 31u64 == 0x8000_0000)
        by (bit_vector);
    assert((vis0 & 0x8000_0000 != 0) == (act0 & 0x8000_0000 != 0) && (vis0 & 0x1_0000 != 0) == (act0
        & 0x1_0000 != 0)) by (bit_vector)
        requires
            act0 == (vis0 & !0x6000_0000u64) | f0,
            f0 & !0x20u64 == 0,
    ;
    assert((vis4 & 0x20 != 0) == (act4 & 0x20 != 0) && (vis4 & 0x1000 != 0) == (act4 & 0x1000 != 0)
        && (vis4 & 0x2_0000 != 0) == (act4 & 0x2_0000 != 0) && vis4 & 0x80_0000 == 0 && act4
        & 0x80_0000 == 0) by (bit_vector)
        requires
            act4 == (vis4 & !0x1_0388_6040u64) | 0x40 | f4,
            vis4 == (act4 & !0x1_0388_6040u64) | (shadow & 0x1_0388_6040u64),
            shadow & !0x40u64 == 0,
            f4 & !0x2000u64 == 0,
    ;
    assert(bit(s.cr0, 31) == bit(t.cr0, 31) && bit(s.cr0, 16) == bit(t.cr0, 16));
    assert(bit(s.cr4, 5) == bit(t.cr4, 5) && bit(s.cr4, 17) == bit(t.cr4, 17));
    assert(bit(s.cr4, 12) == bit(t.cr4, 12) && bit(s.cr4, 23) == bit(t.cr4, 23));
    assert(s.efer == t.efer && s.cs_l == t.cs_l && s.tr_16bit == t.tr_16bit && s.cr3 == t.cr3);
}

/// hv's MOV of `value` to CR0 that doesn't fault, of `len` bytes, from record `before` to `after`
/// through `mid`, where it completed (`child::spec::write_cr0`), leaves registers that differ from
/// `mid`'s in CR0, which the child reads as the value that the MOV writes, and IA32_EFER.
proof fn lemma_cr0_held<B: ControlBlock>(
    before: Record<B>,
    mid: Record<B>,
    after: Record<B>,
    value: u64,
    len: u8,
)
    requires
        completes(before, mid, len),
        after == (Record { block: after.block, ..before }),
        !mov_to_cr0_faults(root::cr_state(before.block.guest()), value),
        after.block.guest() == child::write_cr0(
            before.block.guest(),
            value,
            len,
            B::spec_fixed(),
        ).0,
    ensures
        held(after, after.limits.features) == held(mid, mid.limits.features).insert(
            name::CR0.0 as nat,
            cr0_after_mov(value) as int,
        ).insert(
            name::EFER.0 as nat,
            efer_after_mov_to_cr0(root::cr_state(before.block.guest()), value) as int,
        ),
{
    broadcast use vstd::set_lib::range_set_properties;

    let f = before.limits.features;
    let (cr0, efer) = (name::CR0.0 as nat, name::EFER.0 as nat);
    let x = cr0_after_mov(value);
    let f0 = B::spec_fixed().cr0;
    B::lemma_fixed();
    assert(OWNED_CR0 == 0xe000_0020 && CHILD_CR0 == 0x6000_0000) by (compute_only);
    assert((((x & !0x6000_0000u64) | f0) & !0xe000_0020u64) | ((x & 0xe000_0020u64)
        & 0xe000_0020u64) == x) by (bit_vector)
        requires
            f0 & !0x20u64 == 0,
    ;
    assert forall|i: nat|
        #![trigger names().contains(i)]
        names().contains(i) && i != cr0 && i != efer implies held(after, f)[i] == held(
        mid,
        f,
    )[i] by {
        if i != XSAVE_REST {
            lemma_loc(i);
        }
    }
    assert(names().contains(cr0) && names().contains(efer));
    assert(held(after, f) =~= held(mid, f).insert(cr0, x as int).insert(
        efer,
        efer_after_mov_to_cr0(root::cr_state(before.block.guest()), value) as int,
    ));
}

/// hv's MOV from CR8 to general register `gpr`, of `len` bytes, from record `before` to `after`,
/// with the record's task priority in the register (`mid`) and then the instruction completed, is
/// hv-spec's `cr_effect` of the registers that `before` holds.
pub proof fn lemma_cr8_read<B: ControlBlock>(
    before: Record<B>,
    mid: Record<B>,
    after: Record<B>,
    gpr: u8,
    len: u8,
    m: Report,
)
    requires
        serves(before, m, 8, CrOp::Read { gpr }, len),
        mid == (Record { block: mid.block, ..before }),
        mid.block.guest() == before.block.guest().with_reg(Reg::Gpr(gpr), before.cr8 as u64),
        completes(mid, after, len),
    ensures
        held(after, after.limits.features) == cr_effect(m, held(before, before.limits.features)),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (f, regs) = (before.limits.features, held(before, before.limits.features));
    let (r, cr8) = (model::gpr(gpr as nat), name::CR8.0 as nat);
    assert forall|i: nat|
        #![trigger names().contains(i)]
        names().contains(i) && i != r implies held(mid, f)[i] == regs[i] by {
        if i != XSAVE_REST {
            lemma_loc(i);
        }
    }
    assert(names().contains(r) && names().contains(cr8));
    assert(held(mid, f) =~= regs.insert(r, before.cr8 as int));
    assert(reg_value(regs, cr8) == before.cr8 as int);
    lemma_completed_held(mid, after, len);
    lemma_redo(held(mid, f), m);
    reveal(cr_effect);
}

/// hv's MOV to CR8 from general register `gpr` of a value below 16, of `len` bytes, from record
/// `before` to `after`, with the value as the record's task priority and the instruction completed,
/// is hv-spec's `cr_effect` of the registers that `before` holds.
pub proof fn lemma_cr8_written<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    gpr: u8,
    len: u8,
    m: Report,
)
    requires
        serves(before, m, 8, CrOp::Write { gpr }, len),
        child::source(before.block.guest(), gpr) >> 4 == 0,
        completes(
            Record { cr8: child::source(before.block.guest(), gpr) as u8, ..before },
            after,
            len,
        ),
    ensures
        held(after, after.limits.features) == cr_effect(m, held(before, before.limits.features)),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (f, regs) = (before.limits.features, held(before, before.limits.features));
    let value = child::source(before.block.guest(), gpr);
    let mid = Record { cr8: value as u8, ..before };
    let cr8 = name::CR8.0 as nat;
    assert(value < 16) by (bit_vector)
        requires
            value >> 4u64 == 0,
    ;
    assert forall|i: nat|
        #![trigger names().contains(i)]
        names().contains(i) && i != cr8 implies held(mid, f)[i] == regs[i] by {
        if i != XSAVE_REST {
            lemma_loc(i);
        }
    }
    assert(names().contains(cr8));
    assert(held(mid, f) =~= regs.insert(cr8, value as int));
    lemma_agrees_held(before, gpr);
    lemma_completed_held(mid, after, len);
    lemma_redo(held(mid, f), m);
    reveal(cr_effect);
}

/// A stage B VP's MOV to CR8 from general register `gpr`, which exit `m` reports (`cr8_gpr`),
/// writes the value that hv reads (`child::spec::source`) by hv-spec's `cr8_source` of the VP's
/// model with any APIC side `l` and the PIC's vector `pic`: the vLAPIC's registers include neither
/// the general register nor what 64-bit mode reads.
pub proof fn lemma_cr8_source<B: ControlBlock>(
    rec: Record<B>,
    l: LocalView,
    pic: Option<u8>,
    gpr: u8,
    m: Report,
)
    requires
        gpr < 16,
        cr8_gpr(m) == gpr as nat,
    ensures
        cr8_source(rec.view_b(l, pic).regs, m) == child::source(rec.block.guest(), gpr),
{
    lemma_agrees_b(rec, l, pic, gpr);
    reveal(cr8_source);
}

/// hv's answer `v` to a stage B VP's MOV from CR8 to general register `gpr`, `len` bytes long,
/// from record `before` to `after`, with `v` in the register (`mid`) and then the instruction
/// completed (`child::spec::gpr_answered`), with IA32_DEBUGCTL at 0, as a child's always is, is
/// hv-spec's `cr8_read` of `v` for exit `m`, which reports the register (`cr8_gpr`) and the length,
/// where `before`'s registers hold the delivery that the exit cut short (`cut_held`): of the
/// registers that `before` holds, and of its stage B model with any APIC side `l` and the PIC's
/// vector `pic`.
pub proof fn lemma_cr8_answered<B: ControlBlock>(
    before: Record<B>,
    mid: Record<B>,
    after: Record<B>,
    gpr: u8,
    v: u64,
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        mid == (Record { block: mid.block, ..before }),
        after == (Record { block: after.block, ..before }),
        child::gpr_answered(before.block, mid.block, after.block, gpr, v, len),
        before.block.guest().reg(Reg::DebugCtl) == 0,
        m.instruction_length == len as nat,
        cut_held(held(before, before.limits.features), m),
        gpr < 16,
        cr8_gpr(m) == gpr as nat,
    ensures
        held(after, after.limits.features) == cr8_read(
            held(before, before.limits.features),
            v as nat,
            m,
        ),
        after.view_b(l, pic).regs == cr8_read(before.view_b(l, pic).regs, v as nat, m),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (f, regs) = (before.limits.features, held(before, before.limits.features));
    let r = model::gpr(gpr as nat);
    assert forall|i: nat|
        #![trigger names().contains(i)]
        names().contains(i) && i != r implies held(mid, f)[i] == regs[i] by {
        if i != XSAVE_REST {
            lemma_loc(i);
        }
    }
    assert(names().contains(r));
    lemma_loc(r);
    assert(held(mid, f) =~= regs.insert(r, v as int));
    assert(cut_held(held(mid, f), m));
    assert(completes(mid, after, len));
    lemma_completed(mid, after, len, m, l, pic);
    assert(!vlapic_names().contains(r) && !apic_names().contains(r));
    lemma_side_insert(regs, l, r, v as int);
    reveal(cr8_read);
}

/// hv's MOV to CR0 from general register `gpr`, of `len` bytes, where the processor doesn't fault,
/// from record `before` to `after` through `mid`, where it completed (`child::spec::write_cr0`), is
/// hv-spec's `cr_effect`, of the registers that `before` holds, and of its stage B model with any
/// APIC side `l` and the PIC's vector `pic`.
#[verifier::spinoff_prover]
pub proof fn lemma_cr0_written<B: ControlBlock>(
    before: Record<B>,
    mid: Record<B>,
    after: Record<B>,
    gpr: u8,
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        serves(before, m, 0, CrOp::Write { gpr }, len),
        completes(before, mid, len),
        after == (Record { block: after.block, ..before }),
        !mov_to_cr0_faults(
            root::cr_state(before.block.guest()),
            child::source(before.block.guest(), gpr),
        ),
        after.block.guest() == child::write_cr0(
            before.block.guest(),
            child::source(before.block.guest(), gpr),
            len,
            B::spec_fixed(),
        ).0,
    ensures
        held(after, after.limits.features) == cr_effect(m, held(before, before.limits.features)),
        after.view_b(l, pic).regs == cr_effect(m, before.view_b(l, pic).regs),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (g, f) = (before.block.guest(), before.limits.features);
    let value = child::source(g, gpr);
    let (cr0, efer) = (name::CR0.0 as nat, name::EFER.0 as nat);
    let x = cr0_after_mov(value) as int;
    let y = efer_after_mov_to_cr0(root::cr_state(g), value) as int;
    let (regs, w) = (held(before, f), before.view_b(l, pic));
    B::lemma_fixed();
    lemma_cr0_held(before, mid, after, value, len);
    lemma_completed(before, mid, len, m, l, pic);
    lemma_agrees_b(before, l, pic, gpr);
    lemma_state(regs, g, gpr, B::spec_fixed(), value);
    lemma_state(w.regs, g, gpr, B::spec_fixed(), value);
    assert(!vlapic_names().contains(cr0) && !apic_names().contains(cr0));
    assert(!vlapic_names().contains(efer) && !apic_names().contains(efer));
    lemma_side_insert(held(mid, f), l, cr0, x);
    lemma_side_insert(held(mid, f).insert(cr0, x), l, efer, y);
    assert(after.view_b(l, pic).regs == mid.view_b(l, pic).regs.insert(cr0, x).insert(efer, y));
    reveal(cr_effect);
}

/// hv's MOV to CR4 from general register `gpr`, of `len` bytes, where the processor doesn't fault,
/// from record `before` to `after` through `mid`, where it completed (`child::spec::write_cr4`), is
/// hv-spec's `cr_effect`, of the registers that `before` holds, and of its stage B model with any
/// APIC side `l` and the PIC's vector `pic`.
#[verifier::spinoff_prover]
pub proof fn lemma_cr4_written<B: ControlBlock>(
    before: Record<B>,
    mid: Record<B>,
    after: Record<B>,
    gpr: u8,
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        serves(before, m, 4, CrOp::Write { gpr }, len),
        completes(before, mid, len),
        after == (Record { block: after.block, ..before }),
        !mov_to_cr4_faults(
            child_cr4_features(),
            root::cr_state(before.block.guest()),
            child::source(before.block.guest(), gpr),
        ),
        after.block.guest() == child::write_cr4(
            before.block.guest(),
            child::source(before.block.guest(), gpr),
            len,
            B::spec_fixed(),
        ).0,
    ensures
        held(after, after.limits.features) == cr_effect(m, held(before, before.limits.features)),
        after.view_b(l, pic).regs == cr_effect(m, before.view_b(l, pic).regs),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (g, f, f4) = (before.block.guest(), before.limits.features, B::spec_fixed().cr4);
    let value = child::source(g, gpr);
    let cr4 = name::CR4.0 as nat;
    let (regs, w) = (held(before, f), before.view_b(l, pic));
    B::lemma_fixed();
    crate::vps::regs::proofs::lemma_cr4_written(value, f4);
    assert forall|i: nat|
        #![trigger names().contains(i)]
        names().contains(i) && i != cr4 implies held(after, f)[i] == held(mid, f)[i] by {
        if i != XSAVE_REST {
            lemma_loc(i);
        }
    }
    assert(names().contains(cr4));
    assert(held(after, f) =~= held(mid, f).insert(cr4, value as int));
    lemma_completed(before, mid, len, m, l, pic);
    lemma_agrees_b(before, l, pic, gpr);
    lemma_state(regs, g, gpr, B::spec_fixed(), value);
    lemma_state(w.regs, g, gpr, B::spec_fixed(), value);
    assert(!vlapic_names().contains(cr4) && !apic_names().contains(cr4));
    lemma_side_insert(held(mid, f), l, cr4, value as int);
    assert(after.view_b(l, pic).regs == mid.view_b(l, pic).regs.insert(cr4, value as int));
    reveal(cr_effect);
}

/// hv's refusal with #GP(0), from record `before` to `after`, as `switch::handled::lemma_raised`
/// takes it, of an access `op` to control register `cr`, `len` bytes long, that hv refuses
/// (`child::spec::cr_access`'s `gp`), is hv-spec's `cr_effect`, of the registers that `before`
/// holds, and of its stage B model with any APIC side `l` and the PIC's vector `pic`.
#[verifier::spinoff_prover]
pub proof fn lemma_cr_refused<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    cr: u8,
    op: CrOp,
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        serves(before, m, cr, op, len),
        child::cr_access(before.block.guest(), before.cr8, cr, op, len, B::spec_fixed()).2
            == child::gp(),
        ({
            let g = before.block.guest();
            let kept = if g.reg(Reg::Cr0) & 1 != 0 {
                Some(0u32)
            } else {
                None
            };
            &&& after == Record {
                block: after.block,
                redo: Some(Injection::Exception { vector: 13, error_code: kept }),
                redo_pic: after.redo_pic,
                ..before
            }
            &&& after.block.guest() == g.with_reg(Reg::Rflags, g.reg(Reg::Rflags) | RFLAGS_RF)
        }),
    ensures
        held(after, after.limits.features) == cr_effect(m, held(before, before.limits.features)),
        after.view_b(l, pic).regs == cr_effect(m, before.view_b(l, pic).regs),
{
    let g = before.block.guest();
    assert(OWNED_CR0 == 0xe000_0020) by (compute_only);
    assert(0xe000_0020u64 & 1 == 0) by (bit_vector);
    lemma_raised(before, after, 13, Some(0u32), l, pic);
    if let CrOp::Write { gpr } = op {
        let value = child::source(g, gpr);
        let w = before.view_b(l, pic);
        B::lemma_fixed();
        lemma_agrees_b(before, l, pic, gpr);
        lemma_state(held(before, before.limits.features), g, gpr, B::spec_fixed(), value);
        lemma_state(w.regs, g, gpr, B::spec_fixed(), value);
        if cr == 8 {
            assert(value >= 16) by (bit_vector)
                requires
                    value >> 4u64 != 0,
            ;
        }
    }
    reveal(cr_effect);
}

/// An access `op` to control register `cr`, `len` bytes long, that hv leaves to the VMM
/// (`child::spec::cr_access`'s `Handled::Vmm`) keeps registers that hold the delivery that the exit
/// cut short: hv-spec's `cr_effect` gives back the registers that record `rec` holds, and those of
/// its stage B model with any APIC side `l` and the PIC's vector `pic`.
pub proof fn lemma_cr_vmm<B: ControlBlock>(
    rec: Record<B>,
    cr: u8,
    op: CrOp,
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        serves(rec, m, cr, op, len),
        child::cr_access(rec.block.guest(), rec.cr8, cr, op, len, B::spec_fixed()).2 is Vmm,
    ensures
        cr_effect(m, held(rec, rec.limits.features)) == held(rec, rec.limits.features),
        cr_effect(m, rec.view_b(l, pic).regs) == rec.view_b(l, pic).regs,
{
    lemma_redo(held(rec, rec.limits.features), m);
    lemma_cut_held_b(rec, m, l, pic);
    lemma_redo(rec.view_b(l, pic).regs, m);
    reveal(cr_effect);
}

} // verus!
