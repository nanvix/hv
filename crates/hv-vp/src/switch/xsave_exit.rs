// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's XSETBV, and its RDMSR and WRMSR of IA32_XSS, which hv answers (`child::own::handle`),
//! give the registers that hv-spec's `exit::handled::msr` gives them (#2232): `xsetbv_effect`, and
//! `msr_effect` for IA32_XSS. Each holds over the registers that the VP's
//! record holds (`vps::regs::spec::held`), and over its stage B model (`Record::view_b`), under
//! `switch::msr_exit::serves`'s premises, as `msr_exit`'s lemmas state them:
//! - `lemma_xsetbv`: an XSETBV that hv-vp's `exits::xsetbv` takes sets XCR0 and completes, as
//!   `xsetbv_effect`'s completion;
//! - `lemma_xsetbv_refused`: one that it refuses raises #GP(0), as `xsetbv_effect`'s `raised`;
//! - `lemma_xss_read`: an RDMSR of IA32_XSS answers the record's value in EDX:EAX and completes,
//!   as `msr_read`;
//! - `lemma_xss_written`: a WRMSR of 0 to IA32_XSS, which `exits::write_xss` takes, sets it and
//!   completes, as `msr_written`.
//!
//! hv refuses a WRMSR of another value to IA32_XSS with #GP(0), which is `msr_exit::lemma_refused`'s
//! (`msr_exit::refuses`). hv-vp's `exits::xsetbv` checks the value against the components that the
//! VP's CPUID enables and that the CPU supports (`host`, `child::own::spec::hosted`), and hv-spec
//! against the VP's alone, so XSETBV's lemmas take a `host` that supports every component that the
//! VP's CPUID enables. The lemmas take the record that `child::own::handle` leaves
//! (`child::own::spec::effect`); that it leaves it under these premises waits for #2232's
//! composition.

use vstd::arithmetic::power2::lemma2_to64;
use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::bits::mask;
use hv_hwspec::cr::xsetbv_faults;
use hv_spec::abi::apic::{apic_names, vlapic_names};
use hv_spec::abi::reg_value;
use hv_spec::abi::registers::xcr0_valid;
use hv_spec::exit::ExitInfo as Report;
use hv_spec::exit::handled::msr::proofs::lemma_view_xcr0_valid;
use hv_spec::exit::handled::msr::{ecx, msr_effect, view_table, xsetbv_effect};
use hv_spec::exit::{cpuid_view, msr_written};
use hv_spec::prim::{ROOT, Regs, VpRef};
use hv_spec::state::State;
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::guest::Reg;
use hv_virt::reflect::RFLAGS_RF;

use crate::apic::history::LocalView;
use crate::child::spec::msr_answered;
use crate::record::Record;
use crate::root::spec::edx_eax;
use crate::switch::handled::{lemma_completed, lemma_raised};
use crate::switch::msr_exit::{effect, lemma_side_insert, lemma_value, serves};
use crate::switch::stage_b::hlt::completes;
use crate::switch::stage_b::lemma_view_b_regs;
use crate::switch::synthetic::lemma_msr_read;
use crate::switch::view::lemma_held;
use crate::switch::{CHILD_XSTATE, IA32_XSS};
use crate::vps::policy::spec::{lemma_limits_ok, limits_ok};
use crate::vps::regs::proofs::lemma_loc;
use crate::vps::regs::spec::{held, names};
use crate::vps::xsave::proofs::{lemma_features_within, lemma_xcr0_ok};

verus! {

/// hv-spec's effect of the XSETBV by VP `v` of state `s`, which exit `m` reports, on registers
/// `regs` (`exit::handled`'s, for `Exit::Xsetbv`).
pub open spec fn xsetbv(s: State, v: VpRef, m: Report, regs: Regs) -> Regs {
    xsetbv_effect(m, regs, cpuid_view(s, v))
}

/// hv-vp's `exits::xsetbv` refuses the XSETBV of the VP of record `rec`, on a CPU that supports
/// the XSAVE components `host` in XCR0: its ECX and EDX:EAX, against the components that the
/// record's limits enable and the CPU supports, of those that a child may (`CHILD_XSTATE`).
pub open spec fn faults<B: ControlBlock>(rec: Record<B>, host: u64) -> bool {
    let g = rec.block.guest();
    xsetbv_faults(g.reg(Reg::Gpr(1)) as u32, edx_eax(g), rec.limits.features & host & CHILD_XSTATE)
}

/// ECX, as hv reads it from record `rec`, is hv-spec's `ecx` of the registers that the record
/// holds, and of its stage B model with any APIC side `l` and the PIC's vector `pic`.
proof fn lemma_ecx<B: ControlBlock>(rec: Record<B>, l: LocalView, pic: Option<u8>)
    ensures
        ecx(held(rec, rec.limits.features)) == rec.block.guest().reg(Reg::Gpr(1)) as u32 as nat,
        ecx(rec.view_b(l, pic).regs) == rec.block.guest().reg(Reg::Gpr(1)) as u32 as nat,
{
    let rcx = name::RCX.0 as nat;
    let w = rec.view_b(l, pic);
    let x = rec.block.guest().reg(Reg::Gpr(1));
    lemma_view_b_regs(rec, l, pic, rcx);
    lemma_held(rec, w.events, rcx);
    assert(rec.view(w.events).regs == held(rec, rec.limits.features));
    lemma2_to64();
    assert(x as u32 == x % 0x1_0000_0000) by (bit_vector);
}

/// For a child's VP `v` of state `s`, with record `rec`'s limits, on a CPU that supports in XCR0
/// every component that the VP's CPUID enables (`host`), XCR0 `value` is valid for the table of the
/// VP's CPUID view (hv-spec's `xcr0_valid`) exactly where XSETBV takes it with ECX 0, as hv-vp's
/// `exits::xsetbv` checks it.
proof fn lemma_valid<B: ControlBlock>(s: State, v: VpRef, rec: Record<B>, host: u64, value: u64)
    requires
        v.partition != ROOT,
        limits_ok(s.vp(v).cpuid, rec.limits),
        rec.limits.features & !host == 0,
    ensures
        xcr0_valid(view_table(cpuid_view(s, v)), value as int) == !xsetbv_faults(
            0,
            value,
            rec.limits.features & host & CHILD_XSTATE,
        ),
{
    let (t, f) = (s.vp(v).cpuid, rec.limits.features);
    lemma_view_xcr0_valid(s, v, value as int);
    lemma_limits_ok(t, rec.limits);
    lemma_features_within(t);
    assert(f & host & 0x2e7u64 == f) by (bit_vector)
        requires
            f & !host == 0,
            f & !0x2e7u64 == 0,
    ;
    if xcr0_valid(t, value as int) {
        lemma_xcr0_ok(value, f);
    } else {
        assert(1u64 << 0u64 == 1 && 1u64 << 1u64 == 2 && 1u64 << 2u64 == 4) by (bit_vector);
        assert(mask(7, 5) == 0xe0) by (compute);
        assert(value & !f != 0 || value & 1 == 0 || value & 4 != 0 && value & 2 == 0 || (value
            & 0xe0) >> 5u64 != 0 && ((value & 0xe0) >> 5u64 != 7 || value & 4 == 0 || value & 2
            == 0)) by (bit_vector)
            requires
                !(value & !f == 0 && value & 1 != 0 && (value & 4 != 0 ==> value & 2 != 0) && (value
                    & 0xe0 == 0 || value & 0xe0 == 0xe0 && value & 4 != 0)),
        ;
    }
}

/// hv's handling of an XSETBV that hv-vp's `exits::xsetbv` takes (not `faults`), of `len` bytes,
/// from record `before` to `after`, on a CPU that supports in XCR0 every component that the VP's
/// CPUID enables (`host`): XCR0 takes EDX:EAX and the instruction completes, which is hv-spec's
/// `xsetbv_effect`, of the registers that `before` holds, and of its stage B model with any APIC
/// side `l` and the PIC's vector `pic`.
pub proof fn lemma_xsetbv<B: ControlBlock>(
    s: State,
    v: VpRef,
    before: Record<B>,
    after: Record<B>,
    host: u64,
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        serves(s, v, before, m, len),
        before.limits.features & !host == 0,
        !faults(before, host),
        completes(Record { xcr0: edx_eax(before.block.guest()), ..before }, after, len),
    ensures
        held(after, after.limits.features) == xsetbv(s, v, m, held(before, before.limits.features)),
        after.view_b(l, pic).regs == xsetbv(s, v, m, before.view_b(l, pic).regs),
{
    let value = edx_eax(before.block.guest());
    let (f, regs) = (before.limits.features, held(before, before.limits.features));
    let xfem = name::XFEM.0 as nat;
    let mid = Record { xcr0: value, ..before };
    assert forall|i: nat|
        #![trigger names().contains(i)]
        names().contains(i) && i != xfem implies held(mid, f)[i] == regs[i] by {
        if i != hv_spec::abi::xsave::XSAVE_REST {
            lemma_loc(i);
        }
    }
    lemma_loc(xfem);
    assert(names().contains(xfem));
    assert(held(mid, f) =~= regs.insert(xfem, value as int));
    lemma_completed(mid, after, len, m, l, pic);
    lemma_value(before, l, pic);
    lemma_ecx(before, l, pic);
    assert(!vlapic_names().contains(xfem) && !apic_names().contains(xfem));
    lemma_side_insert(regs, l, xfem, value as int);
    assert(mid.view_b(l, pic).regs == before.view_b(l, pic).regs.insert(xfem, value as int));
    lemma_valid(s, v, before, host, value);
    reveal(xsetbv_effect);
}

/// hv's refusal with #GP(0), from record `before` to `after`, as `switch::handled::lemma_raised`
/// takes it, of an XSETBV that hv-vp's `exits::xsetbv` refuses (`faults`) on a CPU that supports in
/// XCR0 every component that the VP's CPUID enables (`host`), is hv-spec's `xsetbv_effect`, of the
/// registers that `before` holds, and of its stage B model with any APIC side `l` and the PIC's
/// vector `pic`.
pub proof fn lemma_xsetbv_refused<B: ControlBlock>(
    s: State,
    v: VpRef,
    before: Record<B>,
    after: Record<B>,
    host: u64,
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        serves(s, v, before, m, len),
        before.limits.features & !host == 0,
        faults(before, host),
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
        held(after, after.limits.features) == xsetbv(s, v, m, held(before, before.limits.features)),
        after.view_b(l, pic).regs == xsetbv(s, v, m, before.view_b(l, pic).regs),
{
    lemma_raised(before, after, 13, Some(0u32), l, pic);
    lemma_value(before, l, pic);
    lemma_ecx(before, l, pic);
    lemma_valid(s, v, before, host, edx_eax(before.block.guest()));
    reveal(xsetbv_effect);
}

/// hv's answer to an RDMSR of IA32_XSS, `len` bytes long, from record `before` to `after`, with
/// the record's IA32_XSS in EDX:EAX and the instruction completed, through record `mid`
/// (`child::spec::msr_answered`), is hv-spec's `msr_effect`, of the registers that `before` holds,
/// and of its stage B model with any APIC side `l` and the PIC's vector `pic`.
pub proof fn lemma_xss_read<B: ControlBlock>(
    s: State,
    v: VpRef,
    before: Record<B>,
    mid: Record<B>,
    after: Record<B>,
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        serves(s, v, before, m, len),
        mid == (Record { block: mid.block, ..before }),
        after == (Record { block: after.block, ..before }),
        msr_answered(before.block, mid.block, after.block, before.msrs[6], len),
    ensures
        held(after, after.limits.features) == effect(
            s,
            v,
            IA32_XSS,
            false,
            m,
            held(before, before.limits.features),
        ),
        after.view_b(l, pic).regs == effect(s, v, IA32_XSS, false, m, before.view_b(l, pic).regs),
{
    let xss = name::XSS.0 as nat;
    let regs = held(before, before.limits.features);
    let w = before.view_b(l, pic);
    lemma_msr_read(before, mid, after, before.msrs[6], len, m, l, pic);
    lemma_held(before, w.events, xss);
    lemma_loc(xss);
    assert(before.view(w.events).regs == regs);
    assert(!vlapic_names().contains(xss) && !apic_names().contains(xss));
    assert(reg_value(w.regs, xss) == reg_value(regs, xss));
    reveal(msr_effect);
}

/// hv's WRMSR of 0 to IA32_XSS, of `len` bytes, which `exits::write_xss` takes, from record
/// `before` to `after`: the record's IA32_XSS takes 0, and the instruction completes, which is
/// hv-spec's `msr_effect`, of the registers that `before` holds, and of its stage B model with any
/// APIC side `l` and the PIC's vector `pic`.
pub proof fn lemma_xss_written<B: ControlBlock>(
    s: State,
    v: VpRef,
    before: Record<B>,
    after: Record<B>,
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        serves(s, v, before, m, len),
        edx_eax(before.block.guest()) == 0,
        after.msrs@ == before.msrs@.update(6, 0),
        completes(Record { msrs: after.msrs, ..before }, after, len),
    ensures
        held(after, after.limits.features) == effect(
            s,
            v,
            IA32_XSS,
            true,
            m,
            held(before, before.limits.features),
        ),
        after.view_b(l, pic).regs == effect(s, v, IA32_XSS, true, m, before.view_b(l, pic).regs),
{
    let (f, regs) = (before.limits.features, held(before, before.limits.features));
    let xss = name::XSS.0 as nat;
    let mid = Record { msrs: after.msrs, ..before };
    assert forall|i: nat|
        #![trigger names().contains(i)]
        names().contains(i) && i != xss implies held(mid, f)[i] == regs[i] by {
        if i != hv_spec::abi::xsave::XSAVE_REST {
            lemma_loc(i);
        }
    }
    lemma_loc(xss);
    assert(names().contains(xss));
    assert(held(mid, f) =~= regs.insert(xss, 0));
    lemma_completed(mid, after, len, m, l, pic);
    lemma_value(before, l, pic);
    assert(!vlapic_names().contains(xss) && !apic_names().contains(xss));
    lemma_side_insert(regs, l, xss, 0);
    assert(mid.view_b(l, pic).regs == before.view_b(l, pic).regs.insert(xss, 0));
    reveal(msr_effect);
    reveal(msr_written);
}

} // verus!
