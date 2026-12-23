// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Register results that hv's handlers for the exits that it serves itself (`child::Handled`)
//! share, stated as hv-spec's helpers for `exit::handled_effect` (`exit::handled`), over the
//! registers that the VP's record holds (`vps::regs::spec::held`), which are its view in stage A,
//! and over its model in stage B (`Record::view_b`) (#2232). Each holds only under its premises,
//! which the handlers' proofs discharge:
//! - `lemma_redo`: hv-spec's `redo` leaves unchanged registers that already hold the delivery that
//!   the exit cut short (`switch::exited::cut_held`). It doesn't prove that `child::keep` gives
//!   such registers; `switch::exited::lemma_held_saved` does, for a record whose delivery to redo
//!   is `child::spec_keep`'s and an exit that the backend reports as `m`.
//! - `lemma_completed`: hv's completion of the instruction (`stage_b::hlt::completes`), with
//!   IA32_DEBUGCTL at 0, from registers that satisfy `cut_held`, is hv-spec's `completed`.
//! - `lemma_raised`: hv's raising of a fault at the instruction, which sets RFLAGS.RF and makes the
//!   fault the record's delivery to redo, without its error code in real mode, is hv-spec's
//!   `raised`, given that hv owns no CR0.PE.
//!
//! These aren't every way that hv finishes such an exit: for a reflected exception that shuts the
//! child down, hv clears the delivery that it would redo (hv-spec's
//! `exit::handled::reflect::proofs::lemma_shutdown`). Where a handler's own writes fall around
//! these steps depends on the handler, and its proof against hv-spec's effect for its exit composes
//! them in its own order: RDMSR writes RAX and RDX before it completes, but a MOV to CR0
//! (`child::write_cr0`) completes first and then writes CR0 and IA32_EFER. `completed` reads
//! EFER.LMA to advance RIP, so that proof applies `lemma_completed` to the record before those
//! writes. Nor need the record satisfy `cut_held` when the handler completes: `child::handle_exit`
//! sets the delivery to redo (`child::keep`) only after the handler returns, and
//! `child::finish_exit` then sets its PIC mark (`redo_pic`). Completion changes only the block, and
//! `completes` fixes every other field of the record, so the proof applies `lemma_completed` to the
//! records on both sides of completion with the final delivery to redo and PIC mark in place,
//! which `switch::exited::lemma_held_saved` shows satisfy `cut_held`.
//!
//! In stage B, the lemmas take one APIC side and one PIC vector for both records' models, but the
//! handling can change both, through the `Untake` steps of the deliveries that it displaced, where
//! they occur (`stage_b::untake`): an NMI or an external interrupt other than the PIC's goes back
//! to the APIC side as its VMM's event (`child::give_back`), and the PIC's vector goes back to the
//! run page only where the page holds no other (`child::PicBack::ok`). Displaced exceptions and
//! software events aren't put back. So a handler's proof applies the lemmas with the side and the
//! vector after whichever `Untake` steps occur, for both records, as
//! `switch::served::lemma_served_b` states its premise.

use vstd::arithmetic::power2::{lemma2_to64, pow2};
use vstd::prelude::*;

use hv_abi_verus::register::pending_interruption as kind;
use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::{apic_names, vlapic_names, written_regs};
use hv_spec::abi::registers::pending_external;
use hv_spec::abi::{field, reg, reg_value};
use hv_spec::exit::ExitInfo as Report;
use hv_spec::exit::cut_short;
use hv_spec::exit::handled::{completed, raised, redo};
use hv_spec::prim::Regs;
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::event::spec::interruption;
use hv_virt::guest::{Owned, Reg};
use hv_virt::reflect::RFLAGS_RF;

use crate::apic::history::LocalView;
use crate::record::Record;
use crate::switch::exited::cut_held;
use crate::switch::stage_b::hlt::{completes, lemma_completed_held, lemma_past_written};
use crate::vps::regs::proofs::lemma_loc;
use crate::vps::regs::spec::{held, names};

verus! {

/// hv-spec's `redo` keeps registers `regs` that hold the delivery that exit `m` cut short, if it
/// cut one short, with a PIC origin of 0 or 1 (`cut_held`).
pub proof fn lemma_redo(regs: Regs, m: Report)
    requires
        cut_held(regs, m),
    ensures
        redo(regs, m) == regs,
{
    let (pending, origin) = (
        reg(name::PENDING_INTERRUPTION),
        reg(name::PENDING_INTERRUPTION_ORIGIN),
    );
    let c = cut_short(m);
    if c != 0 {
        assert(regs.insert(pending, c) =~= regs);
        assert(regs.insert(pending, c).insert(origin, regs[origin]) =~= regs);
    }
}

/// Where record `r`'s registers hold the delivery that exit `m` cut short (`cut_held`), so do those
/// of its stage B model with APIC side `l` and the PIC's vector `pic`, as the vLAPIC's registers,
/// which the model writes over them, include neither the pending interruption nor its PIC origin.
pub proof fn lemma_cut_held_b<B: ControlBlock>(
    r: Record<B>,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        cut_held(held(r, r.limits.features), m),
    ensures
        cut_held(r.view_b(l, pic).regs, m),
{
    broadcast use vstd::set_lib::range_set_properties;

    assert(!vlapic_names().contains(reg(name::PENDING_INTERRUPTION)));
    assert(!vlapic_names().contains(reg(name::PENDING_INTERRUPTION_ORIGIN)));
}

/// hv's completion of the instruction, `len` bytes long, that the VP exited on, from record
/// `before` to `after` (`hlt::completes`), with IA32_DEBUGCTL at 0, as a child's always is, is
/// hv-spec's `completed` for exit `m` of that length, where `before`'s registers hold the delivery
/// that the exit cut short (`cut_held`): of the registers that `before` holds, and of its stage B
/// model with any APIC side `l` and the PIC's vector `pic`.
pub proof fn lemma_completed<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        completes(before, after, len),
        before.block.guest().reg(Reg::DebugCtl) == 0,
        m.instruction_length == len as nat,
        cut_held(held(before, before.limits.features), m),
    ensures
        held(after, after.limits.features) == completed(held(before, before.limits.features), m),
        after.view_b(l, pic).regs == completed(before.view_b(l, pic).regs, m),
{
    let regs = held(before, before.limits.features);
    lemma_completed_held(before, after, len);
    lemma_redo(regs, m);
    lemma_cut_held_b(before, m, l, pic);
    lemma_redo(before.view_b(l, pic).regs, m);
    lemma_past_written(regs, l, len as nat);
}

/// RFLAGS with RF set is hv-spec's `raised`'s: RF's bit added where it was clear.
proof fn lemma_rf(flags: u64)
    ensures
        (flags | RFLAGS_RF) as int == flags as int + (1 - field(flags as nat, 16, 2)) * pow2(16),
{
    lemma2_to64();
    assert(RFLAGS_RF == 0x1_0000) by (compute_only);
    if flags & 0x1_0000 != 0 {
        assert(flags | 0x1_0000u64 == flags && (flags / 0x1_0000) % 2 == 1) by (bit_vector)
            requires
                flags & 0x1_0000 != 0,
        ;
    } else {
        assert(flags | 0x1_0000u64 == add(flags, 0x1_0000) && flags <= 0xffff_ffff_fffe_ffff && (
        flags / 0x1_0000) % 2 == 0) by (bit_vector)
            requires
                flags & 0x1_0000 == 0,
        ;
        assert(add(flags, 0x1_0000) == flags + 0x1_0000);
    }
}

/// CR0.PE as the child reads it, where hv owns no PE (`Owned::visible`), is the actual bit.
proof fn lemma_pe(owned: Owned, actual: u64)
    requires
        owned.mask & 1 == 0,
    ensures
        (field(owned.visible(actual) as nat, 0, 2) == 1) == (actual & 1 != 0),
{
    lemma2_to64();
    let (mask, shadow) = (owned.mask, owned.shadow);
    assert((((actual & !mask) | (shadow & mask)) % 2 == 1) == (actual & 1 != 0)) by (bit_vector)
        requires
            mask & 1 == 0,
    ;
}

/// Exception `vector`'s pending interruption, with error code `error_code` if it has one, as
/// hv-virt encodes it (`event::spec::interruption`), is hv-spec's `raised`'s: valid, of type 3,
/// with the vector in bits 23:16, and the error code, if any, in bits 63:32 with bit 4 set. It
/// isn't an external interrupt, so it has no PIC origin.
proof fn lemma_exception(vector: u8, error_code: Option<u32>)
    ensures
        ({
            let v = interruption(Some(Injection::Exception { vector, error_code }));
            let error = match error_code {
                Some(code) => 0x10 + 0x1_0000_0000 * field(code as nat, 0, 0x1_0000_0000) as int,
                None => 0,
            };
            &&& v as int == 1 + 2 * 3 + 0x1_0000 * field(vector as nat, 0, 0x100) as int + error
            &&& !pending_external(v as int)
        }),
{
    lemma2_to64();
    let v = interruption(Some(Injection::Exception { vector, error_code }));
    let x = vector as u64;
    let z = (0u8 & 0xf) as u64;
    assert(0u8 & 0xfu8 == 0) by (bit_vector);
    assert(pow2(0) == 1);
    assert(field(vector as nat, 0, 0x100) == vector as nat);
    match error_code {
        Some(code) => {
            let c = code as u64;
            assert(v == 1u64 | (3u64 << 1u64) | (z << 5u64) | (x << 16u64) | 0x10u64 | (c
                << 32u64));
            assert(1u64 | (3u64 << 1u64) | (z << 5u64) | (x << 16u64) | 0x10u64 | (c << 32u64)
                == add(add(0x17, mul(x, 0x1_0000)), mul(c, 0x1_0000_0000)) && ((1u64 | (3u64
                << 1u64) | (z << 5u64) | (x << 16u64) | 0x10u64 | (c << 32u64)) / 2) % 8 == 3)
                by (bit_vector)
                requires
                    x < 0x100,
                    c < 0x1_0000_0000,
                    z == 0,
            ;
            assert(mul(x, 0x1_0000) == x * 0x1_0000);
            assert(mul(c, 0x1_0000_0000) == c * 0x1_0000_0000);
            assert(add(0x17, mul(x, 0x1_0000)) == 0x17 + x * 0x1_0000);
            assert(add(add(0x17, mul(x, 0x1_0000)), mul(c, 0x1_0000_0000)) == 0x17 + x * 0x1_0000
                + c * 0x1_0000_0000);
            assert(field(code as nat, 0, 0x1_0000_0000) == code as nat);
            assert(v as int == 1 + 2 * 3 + 0x1_0000 * vector as int + 0x10 + 0x1_0000_0000
                * code as int);
        },
        None => {
            assert(v == 1u64 | (3u64 << 1u64) | (z << 5u64) | (x << 16u64));
            assert(1u64 | (3u64 << 1u64) | (z << 5u64) | (x << 16u64) == add(7, mul(x, 0x1_0000))
                && ((1u64 | (3u64 << 1u64) | (z << 5u64) | (x << 16u64)) / 2) % 8 == 3)
                by (bit_vector)
                requires
                    x < 0x100,
                    z == 0,
            ;
            assert(mul(x, 0x1_0000) == x * 0x1_0000);
            assert(add(7, mul(x, 0x1_0000)) == 7 + x * 0x1_0000);
            assert(v as int == 1 + 2 * 3 + 0x1_0000 * vector as int);
        },
    }
    assert((v as int / 2) % 8 == 3);
    assert(kind::EXTERNAL_INTERRUPT == 0) by (compute_only);
    reveal(pending_external);
    assert(!pending_external(v as int));
}

/// hv-spec's `raised` reads and writes none of the vLAPIC's registers, so it commutes with
/// `Record::view_b`'s writes of APIC side `l` over registers `regs`.
proof fn lemma_raised_written(regs: Regs, l: LocalView, vector: nat, error_code: Option<nat>)
    ensures
        ({
            let id = reg(name::INITIAL_APIC_ID);
            let x = l.apic.x2apic_id as int;
            written_regs(raised(regs, vector, error_code), l.apic, l.base, l.deadline).insert(id, x)
                == raised(
                written_regs(regs, l.apic, l.base, l.deadline).insert(id, x),
                vector,
                error_code,
            )
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    let w = written_regs(regs, l.apic, l.base, l.deadline).insert(
        reg(name::INITIAL_APIC_ID),
        l.apic.x2apic_id as int,
    );
    let (rflags, cr0, pending, origin) = (
        reg(name::RFLAGS),
        reg(name::CR0),
        reg(name::PENDING_INTERRUPTION),
        reg(name::PENDING_INTERRUPTION_ORIGIN),
    );
    assert(!vlapic_names().contains(rflags) && !apic_names().contains(rflags));
    assert(!vlapic_names().contains(cr0) && !apic_names().contains(cr0));
    assert(!vlapic_names().contains(pending) && !apic_names().contains(pending));
    assert(!vlapic_names().contains(origin) && !apic_names().contains(origin));
    assert(reg_value(w, rflags) == reg_value(regs, rflags));
    assert(reg_value(w, cr0) == reg_value(regs, cr0));
    assert(w.contains_key(origin) == regs.contains_key(origin));
    assert(written_regs(raised(regs, vector, error_code), l.apic, l.base, l.deadline).insert(
        reg(name::INITIAL_APIC_ID),
        l.apic.x2apic_id as int,
    ) =~= raised(w, vector, error_code));
}

/// hv's raising of fault `vector`, with error code `error_code` if it has one, from record `before`
/// to `after` (`child::handle_exit`'s `Handled::Raise`), is hv-spec's `raised`: RFLAGS.RF set,
/// and the fault as the record's delivery to redo, without its error code in real mode (CR0.PE
/// clear), with any PIC mark, where hv owns no CR0.PE, so that the child reads the bit that hv
/// checks. It is `raised` of the registers that `before` holds, and of its stage B model with any
/// APIC side `l` and the PIC's vector `pic`, the same for both records: the ones after whichever
/// `Untake` steps of the deliveries that the fault displaced occur (see the module's docs).
pub proof fn lemma_raised<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    vector: u8,
    error_code: Option<u32>,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        before.block.guest().cr0_owned.mask & 1 == 0,
        ({
            let g = before.block.guest();
            let kept = if g.reg(Reg::Cr0) & 1 != 0 {
                error_code
            } else {
                None
            };
            &&& after == Record {
                block: after.block,
                redo: Some(Injection::Exception { vector, error_code: kept }),
                redo_pic: after.redo_pic,
                ..before
            }
            &&& after.block.guest() == g.with_reg(Reg::Rflags, g.reg(Reg::Rflags) | RFLAGS_RF)
        }),
    ensures
        ({
            let code = match error_code {
                Some(c) => Some(c as nat),
                None => None,
            };
            &&& held(after, after.limits.features) == raised(
                held(before, before.limits.features),
                vector as nat,
                code,
            )
            &&& after.view_b(l, pic).regs == raised(before.view_b(l, pic).regs, vector as nat, code)
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (g, f) = (before.block.guest(), before.limits.features);
    let regs = held(before, f);
    let code = match error_code {
        Some(c) => Some(c as nat),
        None => None,
    };
    let kept = if g.reg(Reg::Cr0) & 1 != 0 {
        error_code
    } else {
        None
    };
    let (rflags, pending, origin) = (
        name::RFLAGS.0 as nat,
        name::PENDING_INTERRUPTION.0 as nat,
        name::PENDING_INTERRUPTION_ORIGIN.0 as nat,
    );
    assert(names().contains(rflags) && names().contains(pending) && names().contains(
        name::CR0.0 as nat,
    ));
    lemma_rf(g.reg(Reg::Rflags));
    lemma_pe(g.cr0_owned, g.reg(Reg::Cr0));
    lemma_exception(vector, kept);
    assert forall|n: nat|
        #![trigger names().contains(n)]
        names().contains(n) && n != rflags && n != pending && n != origin implies held(after, f)[n]
        == regs[n] by {
        if n != hv_spec::abi::xsave::XSAVE_REST {
            lemma_loc(n);
        }
    }
    let (h, p) = (held(after, f), raised(regs, vector as nat, code));
    assert(h.dom() =~= p.dom());
    assert(h[rflags] == p[rflags]);
    assert(h[pending] == p[pending]);
    assert(h[origin] == p[origin]);
    assert(h =~= p);
    lemma_raised_written(regs, l, vector as nat, code);
}

} // verus!
