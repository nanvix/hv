// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! An exception that hv intercepts in a child and reflects (`child::handle_exit`'s
//! `Exit::Exception`) gives the registers that hv-spec's `exit::handled::reflect::reflected` gives
//! (#2232), over the registers that the VP's record holds (`vps::regs::spec::held`), and over its
//! stage B model (`Record::view_b`), where the exit's report decodes as the exception that hv
//! reflects (`reported`):
//! - `lemma_first`: a cut-short exception that the backend reports (hv-virt's
//!   `exit::spec::ExitInfo::reports`) is the one that hv-spec's `reflect::first` decodes;
//! - `lemma_shutdown_regs`: where the exception shuts the VP down (`child::reflected_off`), hv
//!   clears the delivery that it would redo, which is hv-spec's `reflect::shutdown` case.
//!
//! The exceptions that hv injects (`Reflection::Inject`: hv-spec's `double` and `delivered`)
//! aren't proved here yet (#2232).

use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
use vstd::arithmetic::power2::{lemma2_to64, pow2};
use vstd::prelude::*;

use hv_abi_verus::register::pending_interruption as kind;
use hv_abi_verus::register::register_name as name;
use hv_hwspec::vmx::exit_info::EXIT_EXCEPTION_OR_NMI;
use hv_spec::abi::apic::{apic_names, vlapic_names};
use hv_spec::abi::registers::pending_external;
use hv_spec::abi::{field, reg};
use hv_spec::exit::ExitInfo as Report;
use hv_spec::exit::cut_short;
use hv_spec::exit::handled::reflect as model;
use hv_spec::exit::handled::reflect::proofs::lemma_shutdown;
use hv_spec::exit::handled::reflect::{first, pending, reflected, shutdown};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::event::spec::interruption;
use hv_virt::exit::{Exit, ExitInfo};

use crate::apic::history::LocalView;
use crate::child::reflected_off;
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
/// doesn't state yet, so the proofs take it as their premise (#2232).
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

/// Where the delivery that an exit cut short is an exception, as the backend reports it to hv
/// (`ExitInfo::reports`), hv-spec's `reflect::first` decodes that exception's vector from the
/// exit's report `m`: `exit::cut_short` gives the exception's pending interruption only from an
/// IDT-vectoring information that holds a valid exception, with its vector, and every other
/// event's pending interruption has another type in bits 3:1.
pub proof fn lemma_first(info: ExitInfo, m: Report)
    requires
        info.reports(m),
        info.interrupted matches Some(Injection::Exception { .. }),
    ensures
        info.interrupted matches Some(Injection::Exception { vector, .. }) && first(m) == Some(
            vector as nat,
        ),
{
    let (vector, error_code) = match info.interrupted {
        Some(Injection::Exception { vector, error_code }) => (vector, error_code),
        _ => arbitrary(),
    };
    lemma_exception(vector, error_code);
    lemma2_to64();
    let c = cut_short(m);
    match error_code {
        Some(code) => lemma_bits(c, 7, 1, vector as int, 0x100 * code as int),
        None => lemma_bits(c, 7, 0, vector as int, 0),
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

} // verus!
