// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! An exception that hv intercepts in a child and reflects (`child::handle_exit`'s
//! `Exit::Exception`) gives the registers that hv-spec's `exit::handled::reflect::reflected` gives
//! (#2232), over the registers that the VP's record holds (`vps::regs::spec::held`), and over its
//! stage B model (`Record::view_b`), where the exit's report decodes as the exception that hv
//! reflects (`reported`):
//! - `lemma_first`: the delivery that an exit cut short, as the backend reports it (hv-virt's
//!   `exit::spec::ExitInfo::reports`), is an exception exactly where hv-spec's `reflect::first`
//!   decodes one, with its vector;
//! - `lemma_shutdown_regs`: where the exception shuts the VP down (`child::reflected_off`), hv
//!   clears the delivery that it would redo, which is hv-spec's `reflect::shutdown` case;
//! - `lemma_injected_regs`: where hv injects the exception (`child::reflected_on`), it records the
//!   state that the delivery records and makes the injection the delivery to redo, which is
//!   hv-spec's `reflect::double` case for a double fault and its `reflect::delivered` case
//!   otherwise.

use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
use vstd::arithmetic::power2::{lemma2_to64, pow2};
use vstd::prelude::*;

use hv_abi_verus::register::pending_interruption as kind;
use hv_abi_verus::register::register_name as name;
use hv_hwspec::vmx::exit_info::EXIT_EXCEPTION_OR_NMI;
use hv_spec::abi::apic::{apic_names, vlapic_names};
use hv_spec::abi::registers::pending_external;
use hv_spec::abi::{field, reg, reg_value};
use hv_spec::exit::ExitInfo as Report;
use hv_spec::exit::cut_short;
use hv_spec::exit::handled::reflect as model;
use hv_spec::exit::handled::reflect::proofs::lemma_shutdown;
use hv_spec::exit::handled::reflect::{first, pending, reflected, shutdown};
use hv_spec::prim::Regs;
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::event::spec::{event_bits, interruption};
use hv_virt::exit::{Exit, ExitInfo};
use hv_virt::reflect::{Recorded, Reflection, reflection};

use crate::apic::history::LocalView;
use crate::apic::regs::spec::side_regs;
use crate::child::{recorded_of, reflected_off, reflected_on};
use crate::record::Record;
use crate::switch::handled::lemma_exception;
use crate::switch::msr_exit::lemma_side_insert;
use crate::vps::regs::proofs::lemma_loc;
use crate::vps::regs::spec::{held, names};

verus! {

/// Report `m` decodes as exception exit `info`, as hv-spec reads an exception exit (basic reason
/// 0): the exception's vector and kind in its interruption information, its error code, if it has
/// one, a hardware #DB's conditions, and a hardware #PF's address, in its qualification. hv-vmx
/// decodes the exit from the same fields (`exits::event`), which hv-virt's `ExitInfo::reports`
/// doesn't state yet, so the proofs take it as their premise (#2787).
pub open spec fn reported(info: ExitInfo, m: Report) -> bool {
    match info.exit {
        Exit::Exception { vector, error_code, payload, software } => {
            let q = field(m.qualification, 0, pow2(64));
            &&& m.reason == EXIT_EXCEPTION_OR_NMI as nat
            &&& model::vector(m) == vector as nat
            &&& model::software(m) == software
            &&& (field(m.interruption_info, 11, 2) == 1) == (error_code is Some)
            &&& error_code matches Some(code) ==> field(m.interruption_error_code, 0, 0x1_0000_0000)
                == code as nat
            &&& vector == 1 && !software ==> q as u64 & model::DEBUG_CONDITIONS == payload
            &&& vector == 14 && !software ==> q == payload as nat
        },
        _ => false,
    }
}

/// A pending-interruption value made of `low` in bits 3:0, `mid` in bits 15:4, the vector `x` in
/// bits 23:16, and `high` above them: bits 3:0, which hold the valid bit and the type, are `low`,
/// and bits 23:16 are the vector.
proof fn lemma_bits(c: int, low: int, mid: int, x: int, high: int)
    requires
        0 <= low < 16,
        0 <= mid < 0x1000,
        0 <= x < 0x100,
        0 <= high,
        c == low + 16 * mid + 0x1_0000 * x + 0x100_0000 * high,
    ensures
        c % 16 == low,
        (c / 0x1_0000) % 0x100 == x,
{
    lemma_fundamental_div_mod_converse(c, 16, mid + 0x1000 * x + 0x10_0000 * high, low);
    lemma_fundamental_div_mod_converse(c, 0x1_0000, x + 0x100 * high, low + 16 * mid);
    lemma_fundamental_div_mod_converse(x + 0x100 * high, 0x100, high, x);
}

/// The TLFS pending interruption of type `kind`, below 8, with no error code, has the valid bit and
/// the type in bits 3:0.
proof fn lemma_low(kind: u64, vector: u8, insn_len: u8)
    requires
        kind < 8,
    ensures
        event_bits(kind, vector, insn_len) % 16 == 1 + 2 * kind,
{
    let (x, l) = (vector as u64, (insn_len & 0xf) as u64);
    assert((1u64 | (kind << 1u64) | (l << 5u64) | (x << 16u64)) % 16 == add(1, mul(2, kind)))
        by (bit_vector)
        requires
            kind < 8,
    ;
    assert(mul(2, kind) == 2 * kind);
    assert(add(1, mul(2, kind)) == 1 + 2 * kind);
}

/// The pending interruption of a delivery that isn't a hardware exception has another type than
/// an exception's in bits 3:0, which hold the valid bit and the type.
proof fn lemma_not_exception(x: Option<Injection>)
    requires
        !(x matches Some(Injection::Exception { .. })),
    ensures
        interruption(x) % 16 != 7,
{
    match x {
        Some(Injection::Interrupt { vector }) => lemma_low(0, vector, 0),
        Some(Injection::Nmi) => lemma_low(2, 2, 0),
        Some(Injection::Software { vector, insn_len, exception }) => {
            let k: u64 = if !exception {
                4
            } else if vector == 1 {
                5
            } else {
                6
            };
            lemma_low(k, vector, insn_len);
        },
        _ => {},
    }
}

/// hv-spec's `reflect::first` decodes an exception from exit `m` exactly where the delivery that
/// the exit cut short, as the backend reports it to hv (`ExitInfo::reports`), is one, with its
/// vector: `exit::cut_short` gives the exception's pending interruption only from an
/// IDT-vectoring information that holds a valid exception, with its vector, and every other
/// event's pending interruption has another type in bits 3:1.
pub proof fn lemma_first(info: ExitInfo, m: Report)
    requires
        info.reports(m),
    ensures
        first(m) == match info.interrupted {
            Some(Injection::Exception { vector, .. }) => Some(vector as nat),
            _ => None,
        },
{
    lemma2_to64();
    let c = cut_short(m);
    match info.interrupted {
        Some(Injection::Exception { vector, error_code }) => {
            lemma_exception(vector, error_code);
            match error_code {
                Some(code) => lemma_bits(c, 7, 1, vector as int, 0x100 * code as int),
                None => lemma_bits(c, 7, 0, vector as int, 0),
            }
        },
        _ => lemma_not_exception(info.interrupted),
    }
    assert(kind::EXTERNAL_INTERRUPT == 0 && kind::NMI == 2 && kind::EXCEPTION == 3
        && kind::SOFTWARE_INTERRUPT == 4 && kind::PRIVILEGED_SOFTWARE_EXCEPTION == 5
        && kind::SOFTWARE_EXCEPTION == 6) by (compute_only);
    let v = m.idt_vectoring_info;
    let x = field(v, 0, 0x100) as int;
    let t = field(v, 8, 8);
    if field(v, 31, 2) == 0 || t == 1 || t == 7 {
        assert(c == 0);
    } else if t == 0 {
        lemma_bits(c, 1, 0, x, 0);
    } else if t == 2 {
        lemma_bits(c, 5, 0, 2, 0);
    } else if t == 3 {
        let code = field(m.idt_vectoring_error_code, 0, 0x1_0000_0000) as int;
        if field(v, 11, 2) == 1 {
            lemma_bits(c, 7, 1, x, 0x100 * code);
        } else {
            lemma_bits(c, 7, 0, x, 0);
        }
        assert(first(m) == Some(field(v, 0, 0x100)));
    } else {
        let len = if m.instruction_length <= 15 {
            m.instruction_length as int
        } else {
            0
        };
        let soft = if t == 4 {
            4int
        } else if x == 1 {
            5
        } else {
            6
        };
        lemma_bits(c, 1 + 2 * soft, 2 * len, x, 0);
    }
}

/// Where hv shuts the VP down from record `ran` to `rec` for exception exit `info`
/// (`child::reflected_off`), which report `m` reports (`ExitInfo::reports` and `reported`),
/// hv-spec's reflection shuts the VP down too (`reflect::shutdown`), and the record holds the
/// registers that it gives (`reflect::reflected`), which are `ran`'s with no pending interruption
/// and no PIC origin: of the registers that the records hold, and of their stage B models with any
/// APIC side `l` and the PIC's vector `pic`.
pub proof fn lemma_shutdown_regs<B: ControlBlock>(
    ran: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        reflected_off(ran, rec, info),
        info.reports(m),
        reported(info, m),
    ensures
        shutdown(m),
        held(rec, rec.limits.features) == reflected(m, held(ran, ran.limits.features)),
        rec.view_b(l, pic).regs == reflected(m, ran.view_b(l, pic).regs),
{
    broadcast use vstd::set_lib::range_set_properties;

    reveal(reflected_off);
    lemma_first(info, m);
    assert(shutdown(m));
    let f = ran.limits.features;
    let regs = held(ran, f);
    let (pending_id, origin_id) = (
        reg(name::PENDING_INTERRUPTION),
        reg(name::PENDING_INTERRUPTION_ORIGIN),
    );
    assert(names().contains(pending_id) && names().contains(origin_id));
    assert(interruption(None) == 0);
    reveal(pending_external);
    assert forall|n: nat|
        #![trigger names().contains(n)]
        names().contains(n) && n != pending_id && n != origin_id implies held(rec, f)[n]
        == regs[n] by {
        if n != hv_spec::abi::xsave::XSAVE_REST {
            lemma_loc(n);
        }
    }
    let (h, p) = (held(rec, f), pending(regs, 0));
    assert(h.dom() =~= p.dom());
    assert(h[pending_id] == p[pending_id]);
    assert(h[origin_id] == p[origin_id]);
    assert(h =~= p);
    lemma_shutdown(m, regs);
    let w = ran.view_b(l, pic).regs;
    assert(!vlapic_names().contains(pending_id) && !apic_names().contains(pending_id));
    assert(!vlapic_names().contains(origin_id) && !apic_names().contains(origin_id));
    lemma_side_insert(regs, l, pending_id, 0);
    lemma_side_insert(regs.insert(pending_id, 0), l, origin_id, 0);
    assert(w.contains_key(origin_id));
    lemma_shutdown(m, w);
}

/// Registers `regs` with state `r` recorded in RFLAGS, DR6, DR7, and CR2, as delivering an
/// exception records it.
spec fn recording(regs: Regs, r: Recorded) -> Regs {
    regs.insert(reg(name::RFLAGS), r.rflags as int).insert(reg(name::DR6), r.dr6 as int).insert(
        reg(name::DR7),
        r.dr7 as int,
    ).insert(reg(name::CR2), r.cr2 as int)
}

/// Registers `regs` hold state `r` in RFLAGS, DR6, DR7, and CR2.
spec fn records(regs: Regs, r: Recorded) -> bool {
    &&& regs.contains_key(reg(name::RFLAGS)) && regs[reg(name::RFLAGS)] == r.rflags as int
    &&& regs.contains_key(reg(name::DR6)) && regs[reg(name::DR6)] == r.dr6 as int
    &&& regs.contains_key(reg(name::DR7)) && regs[reg(name::DR7)] == r.dr7 as int
    &&& regs.contains_key(reg(name::CR2)) && regs[reg(name::CR2)] == r.cr2 as int
}

/// The pending interruption of a software exception that hv injects, privileged (type 5) for
/// INT1, is hv-spec's: the type in bits 3:1, the instruction's length in bits 8:5, and the vector
/// in bits 23:16. It isn't an external interrupt.
proof fn lemma_software(vector: u8, insn_len: u8)
    ensures
        ({
            let v = interruption(Some(Injection::Software { vector, insn_len, exception: true }));
            let k: int = if vector == 1 {
                5
            } else {
                6
            };
            &&& v as int == 1 + 2 * k + 0x20 * (insn_len as int % 16) + 0x1_0000 * vector as int
            &&& !pending_external(v as int)
        }),
{
    let v = interruption(Some(Injection::Software { vector, insn_len, exception: true }));
    let k: u64 = if vector == 1 {
        5
    } else {
        6
    };
    let (x, l) = (vector as u64, (insn_len & 0xf) as u64);
    assert(insn_len & 0xf < 16 && insn_len & 0xf == insn_len % 16) by (bit_vector);
    assert(v == 1u64 | (k << 1u64) | (l << 5u64) | (x << 16u64));
    assert(1u64 | (k << 1u64) | (l << 5u64) | (x << 16u64) == add(
        add(add(1, mul(2, k)), mul(0x20, l)),
        mul(0x1_0000, x),
    ) && ((1u64 | (k << 1u64) | (l << 5u64) | (x << 16u64)) / 2) % 8 == k) by (bit_vector)
        requires
            k < 8,
            l < 16,
            x < 0x100,
    ;
    assert(mul(2, k) == 2 * k && mul(0x20, l) == 0x20 * l && mul(0x1_0000, x) == 0x1_0000 * x);
    assert(add(1, mul(2, k)) == 1 + 2 * k);
    assert(add(add(1, mul(2, k)), mul(0x20, l)) == 1 + 2 * k + 0x20 * l);
    assert(add(add(add(1, mul(2, k)), mul(0x20, l)), mul(0x1_0000, x)) == 1 + 2 * k + 0x20 * l
        + 0x1_0000 * x);
    reveal(pending_external);
}

/// Where hv injects exception exit `info`'s exception (`Reflection::Inject`) in a VP whose state
/// that a delivery records is `before`, and which report `m` reports, hv-spec's reflection doesn't
/// shut the VP down, and it gives registers `regs`, which hold `before`, with the reflection's
/// state recorded and its injection pending, which isn't an external interrupt: a double fault
/// (`reflect::double`) records a #PF's CR2 only, and otherwise the delivery
/// (`reflect::delivered`) records its RFLAGS.RF, DR6, DR7.GD, and CR2.
proof fn lemma_injected(info: ExitInfo, m: Report, before: Recorded, regs: Regs)
    requires
        info.reports(m),
        reported(info, m),
        records(regs, before),
        reflection(info, before, false) is Inject,
    ensures
        reflection(info, before, false) matches Reflection::Inject { now, recorded, .. } && {
            &&& !shutdown(m)
            &&& !pending_external(interruption(Some(now)) as int)
            &&& reflected(m, regs) == pending(
                recording(regs, recorded),
                interruption(Some(now)) as int,
            )
        },
{
    lemma2_to64();
    lemma_first(info, m);
    reveal(reflected);
    let (vector, error_code, payload, software) = match info.exit {
        Exit::Exception { vector, error_code, payload, software } => (
            vector,
            error_code,
            payload,
            software,
        ),
        _ => arbitrary(),
    };
    let (now, recorded) = match reflection(info, before, false) {
        Reflection::Inject { now, recorded, .. } => (now, recorded),
        _ => arbitrary(),
    };
    let (rflags, dr6, dr7, cr2) = (
        reg(name::RFLAGS),
        reg(name::DR6),
        reg(name::DR7),
        reg(name::CR2),
    );
    assert(field(vector as nat, 0, 0x100) == vector as nat);
    assert(hv_virt::reflect::DR7_GD == model::DR7_GD && hv_virt::reflect::RFLAGS_RF
        == model::RFLAGS_RF) by (compute_only);
    assert(kind::PRIVILEGED_SOFTWARE_EXCEPTION == 5 && kind::SOFTWARE_EXCEPTION == 6
        && kind::EXCEPTION == 3) by (compute_only);
    assert(reg_value(regs, rflags) as u64 == before.rflags && reg_value(regs, dr6) as u64
        == before.dr6 && reg_value(regs, dr7) as u64 == before.dr7 && reg_value(regs, cr2)
        == before.cr2 as int);
    if model::double(m) {
        lemma_exception(8, Some(0));
        assert(field(0nat, 0, 0x1_0000_0000) == 0);
        assert(interruption(Some(now)) as int == model::double_fault());
        assert(recording(regs, recorded) =~= regs.insert(
            cr2,
            model::cr2_after(m, reg_value(regs, cr2)),
        ));
    } else {
        if software {
            lemma_software(vector, info.insn_len);
            assert(field(m.instruction_length, 0, 0x10) == info.insn_len as nat % 16);
        } else {
            lemma_exception(vector, error_code);
            if let Some(c) = error_code {
                assert(field(c as nat, 0, 0x1_0000_0000) == c as nat);
            }
        }
        assert(interruption(Some(now)) as int == model::injected(m));
    }
}

/// Where hv injects the exception of exit `info` from record `ran` to `rec`
/// (`child::reflected_on`), which report `m` reports (`ExitInfo::reports` and `reported`),
/// hv-spec's reflection doesn't shut the VP down, and the record holds the registers that it gives
/// (`reflect::reflected`): of the registers that the records hold, and of their stage B models with
/// any APIC side `l` and the PIC's vector `pic`.
pub proof fn lemma_injected_regs<B: ControlBlock>(
    ran: Record<B>,
    rec: Record<B>,
    info: ExitInfo,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        reflected_on(ran, rec, info),
        info.reports(m),
        reported(info, m),
    ensures
        !shutdown(m),
        held(rec, rec.limits.features) == reflected(m, held(ran, ran.limits.features)),
        rec.view_b(l, pic).regs == reflected(m, ran.view_b(l, pic).regs),
{
    broadcast use vstd::set_lib::range_set_properties;

    reveal(reflected_on);
    let before = recorded_of(ran.block.guest());
    let (now, recorded) = match reflection(info, before, false) {
        Reflection::Inject { now, recorded, .. } => (now, recorded),
        _ => arbitrary(),
    };
    let f = ran.limits.features;
    let regs = held(ran, f);
    let (rflags, dr6, dr7, cr2, pending_id, origin_id) = (
        reg(name::RFLAGS),
        reg(name::DR6),
        reg(name::DR7),
        reg(name::CR2),
        reg(name::PENDING_INTERRUPTION),
        reg(name::PENDING_INTERRUPTION_ORIGIN),
    );
    assert(names().contains(rflags) && names().contains(dr6) && names().contains(dr7)
        && names().contains(cr2) && names().contains(pending_id) && names().contains(origin_id));
    assert(records(regs, before));
    lemma_injected(info, m, before, regs);
    let v = interruption(Some(now)) as int;
    assert forall|n: nat|
        #![trigger names().contains(n)]
        names().contains(n) && n != rflags && n != dr6 && n != dr7 && n != cr2 && n != pending_id
            && n != origin_id implies held(rec, f)[n] == regs[n] by {
        if n != hv_spec::abi::xsave::XSAVE_REST {
            lemma_loc(n);
        }
    }
    let (h, p) = (held(rec, f), pending(recording(regs, recorded), v));
    assert(h.dom() =~= p.dom());
    assert(h[rflags] == p[rflags] && h[dr6] == p[dr6] && h[dr7] == p[dr7] && h[cr2] == p[cr2]);
    assert(h[pending_id] == p[pending_id]);
    assert(h[origin_id] == p[origin_id]);
    assert(h =~= p);
    let w = side_regs(regs, l);
    assert(!vlapic_names().contains(rflags) && !apic_names().contains(rflags));
    assert(!vlapic_names().contains(dr6) && !apic_names().contains(dr6));
    assert(!vlapic_names().contains(dr7) && !apic_names().contains(dr7));
    assert(!vlapic_names().contains(cr2) && !apic_names().contains(cr2));
    assert(!vlapic_names().contains(pending_id) && !apic_names().contains(pending_id));
    assert(!vlapic_names().contains(origin_id) && !apic_names().contains(origin_id));
    assert(w.contains_key(origin_id));
    assert(records(w, before));
    lemma_injected(info, m, before, w);
    assert(side_regs(p, l) =~= pending(recording(w, recorded), v));
}

} // verus!
