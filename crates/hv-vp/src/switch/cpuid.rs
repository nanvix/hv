// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's answer to a child's CPUID, which it serves in the run (`child::cpuid_exit`), is hv-spec's
//! registers for CPUID's own step (`exit::cpuid_return`) (#2774), over the registers that the VP's
//! record holds (`vps::regs::spec::held`), which are its view in stage A, and over its model in
//! stage B (`Record::view_b`): the results in EAX, EBX, ECX, and EDX, each zero-extended, and the
//! instruction completed (`lemma_cpuid_return`). The results are hv-spec's `exit::cpuid_result`
//! for the VP, from its CPUID table and the registers that `abi::cpuid::dynamic` reads, CR4, XCR0,
//! and IA32_XSS (`lemma_child_cpuid`), which the delivery to redo and the vLAPIC's registers leave
//! alone (`lemma_dynamic_kept`).

use vstd::arithmetic::power2::lemma2_to64;
use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::{apic_names, vlapic_names, written_regs};
use hv_spec::abi::{reg, reg_value};
use hv_spec::exit::ExitInfo as Report;
use hv_spec::exit::{cpuid_dynamic, cpuid_result, cpuid_return, dword};
use hv_spec::prim::{ROOT, Regs, VpRef};
use hv_spec::state::{Event, State};
use hv_virt::block::ControlBlock;
use hv_virt::guest::Reg;

use crate::apic::history::LocalView;
use crate::child::spec::{cpuid_answered, with_cpuid};
use crate::exits::cpuid::{child_cpuid, regs32};
use crate::record::Record;
use crate::switch::exited::cut_held;
use crate::switch::handled::lemma_completed;
use crate::switch::stage_b::hlt::completes;
use crate::vps::regs::proofs::lemma_loc;
use crate::vps::regs::spec::{held, names};

verus! {

/// CPUID's results `r` in EAX, EBX, ECX, and EDX, as hv-spec writes them to registers `regs`, each
/// zero-extended (`exit::cpuid_return`, before it completes the instruction).
pub open spec fn cpuid_written(regs: Regs, r: (nat, nat, nat, nat)) -> Regs {
    regs.insert(reg(name::RAX), dword(r.0)).insert(reg(name::RBX), dword(r.1)).insert(
        reg(name::RCX),
        dword(r.2),
    ).insert(reg(name::RDX), dword(r.3))
}

/// Registers `a` and `b` agree on the ones that `abi::cpuid::dynamic` reads: CR4, XCR0, and
/// IA32_XSS.
pub open spec fn dynamic_agree(a: Regs, b: Regs) -> bool {
    &&& reg_value(a, reg(name::CR4)) == reg_value(b, reg(name::CR4))
    &&& reg_value(a, reg(name::XFEM)) == reg_value(b, reg(name::XFEM))
    &&& reg_value(a, reg(name::XSS)) == reg_value(b, reg(name::XSS))
}

/// hv-spec's `dword` of `x` is its low 32 bits.
proof fn lemma_dword(x: nat)
    ensures
        dword(x) == x % 0x1_0000_0000,
{
    lemma2_to64();
    assert(x / 1 == x);
}

/// hv's writes of results `r` (`child::spec::with_cpuid`, in CPUID's 32-bit registers), from record
/// `before` to `mid`, are hv-spec's (`cpuid_written`) over the registers that the record holds.
proof fn lemma_cpuid_held<B: ControlBlock>(
    before: Record<B>,
    mid: Record<B>,
    r: (nat, nat, nat, nat),
)
    requires
        mid == (Record { block: mid.block, ..before }),
        mid.block.guest() == with_cpuid(before.block.guest(), regs32(r)),
    ensures
        held(mid, mid.limits.features) == cpuid_written(held(before, before.limits.features), r),
{
    let f = before.limits.features;
    let (rax, rbx, rcx, rdx) = (
        name::RAX.0 as nat,
        name::RBX.0 as nat,
        name::RCX.0 as nat,
        name::RDX.0 as nat,
    );
    let (h, p) = (held(mid, f), cpuid_written(held(before, f), r));
    assert(names().contains(rax) && names().contains(rbx));
    assert(names().contains(rcx) && names().contains(rdx));
    assert forall|n: nat|
        #![trigger names().contains(n)]
        names().contains(n) && n != rax && n != rbx && n != rcx && n != rdx implies h[n] == held(
        before,
        f,
    )[n] by {
        if n != hv_spec::abi::xsave::XSAVE_REST {
            lemma_loc(n);
        }
    }
    assert(h.dom() =~= p.dom());
    let q = regs32(r);
    lemma_dword(r.0);
    lemma_dword(r.1);
    lemma_dword(r.2);
    lemma_dword(r.3);
    let g = mid.block.guest();
    assert(g.reg(Reg::Gpr(0)) == q.0 as u64 && g.reg(Reg::Gpr(3)) == q.1 as u64);
    assert(g.reg(Reg::Gpr(1)) == q.2 as u64 && g.reg(Reg::Gpr(2)) == q.3 as u64);
    lemma_loc(rax);
    lemma_loc(rbx);
    lemma_loc(rcx);
    lemma_loc(rdx);
    assert(h[rax] == p[rax]);
    assert(h[rbx] == p[rbx]);
    assert(h[rcx] == p[rcx]);
    assert(h[rdx] == p[rdx]);
    assert(h =~= p);
}

/// RAX, RBX, RCX, and RDX are none of the vLAPIC's registers, so hv-spec's writes of them commute
/// with `Record::view_b`'s writes of APIC side `l` over registers `regs`.
proof fn lemma_cpuid_view(regs: Regs, l: LocalView, r: (nat, nat, nat, nat))
    ensures
        ({
            let id = reg(name::INITIAL_APIC_ID);
            let x = l.apic.x2apic_id as int;
            written_regs(cpuid_written(regs, r), l.apic, l.base, l.deadline, l.count).insert(id, x)
                == cpuid_written(
                written_regs(regs, l.apic, l.base, l.deadline, l.count).insert(id, x),
                r,
            )
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (rax, rbx, rcx, rdx) = (reg(name::RAX), reg(name::RBX), reg(name::RCX), reg(name::RDX));
    assert(!vlapic_names().contains(rax) && !apic_names().contains(rax));
    assert(!vlapic_names().contains(rbx) && !apic_names().contains(rbx));
    assert(!vlapic_names().contains(rcx) && !apic_names().contains(rcx));
    assert(!vlapic_names().contains(rdx) && !apic_names().contains(rdx));
    assert(written_regs(cpuid_written(regs, r), l.apic, l.base, l.deadline, l.count).insert(
        reg(name::INITIAL_APIC_ID),
        l.apic.x2apic_id as int,
    ) =~= cpuid_written(
        written_regs(regs, l.apic, l.base, l.deadline, l.count).insert(
            reg(name::INITIAL_APIC_ID),
            l.apic.x2apic_id as int,
        ),
        r,
    ));
}

/// hv's answer to a CPUID, `len` bytes long, from record `before` to `after`, with results `r` in
/// EAX, EBX, ECX, and EDX, in CPUID's 32-bit registers, and the instruction completed, through
/// record `mid` (`child::spec::cpuid_answered`), with IA32_DEBUGCTL at 0, as a child's always is,
/// is hv-spec's `cpuid_return` of `r` for exit `m` of that length, where `before`'s registers hold
/// the delivery that the exit cut short (`cut_held`): of the registers that `before` holds, and of
/// its stage B model with any APIC side `l` and the PIC's vector `pic`.
pub proof fn lemma_cpuid_return<B: ControlBlock>(
    before: Record<B>,
    mid: Record<B>,
    after: Record<B>,
    r: (nat, nat, nat, nat),
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        mid == (Record { block: mid.block, ..before }),
        after == (Record { block: after.block, ..before }),
        cpuid_answered(before.block, mid.block, after.block, regs32(r), len),
        before.block.guest().reg(Reg::DebugCtl) == 0,
        m.instruction_length == len as nat,
        cut_held(held(before, before.limits.features), m),
    ensures
        held(after, after.limits.features) == cpuid_return(
            held(before, before.limits.features),
            r,
            m,
        ),
        after.view_b(l, pic).regs == cpuid_return(before.view_b(l, pic).regs, r, m),
{
    let regs = held(before, before.limits.features);
    lemma_cpuid_held(before, mid, r);
    let (pending, origin) = (
        reg(name::PENDING_INTERRUPTION),
        reg(name::PENDING_INTERRUPTION_ORIGIN),
    );
    assert(cpuid_written(regs, r)[pending] == regs[pending]);
    assert(cpuid_written(regs, r)[origin] == regs[origin]);
    assert(cut_held(held(mid, mid.limits.features), m));
    assert(mid.block.guest().reg(Reg::DebugCtl) == 0);
    assert(completes(mid, after, len));
    lemma_completed(mid, after, len, m, l, pic);
    lemma_cpuid_view(regs, l, r);
    reveal(cpuid_return);
}

/// For a child's VP `v` in state `s` whose CPUID table is record `rec`'s, and whose registers agree
/// with the ones that `rec` holds on the ones that `abi::cpuid::dynamic` reads (`dynamic_agree`),
/// hv's CPUID results (`exits::cpuid::child_cpuid`) are hv-spec's `exit::cpuid_result`, in CPUID's
/// 32-bit registers.
pub proof fn lemma_child_cpuid<B: ControlBlock>(
    rec: Record<B>,
    s: State,
    v: VpRef,
    leaf: nat,
    subleaf: nat,
)
    requires
        v.partition != ROOT,
        s.vp(v).cpuid == rec.view(Set::<Event>::empty()).cpuid,
        dynamic_agree(s.vp(v).regs, held(rec, rec.limits.features)),
    ensures
        child_cpuid(rec, leaf, subleaf) == regs32(cpuid_result(s, v, leaf, subleaf)),
{
    reveal(cpuid_dynamic);
}

/// Record `at`, which is `ran` but for its delivery to redo and its PIC mark, holds the registers
/// that `abi::cpuid::dynamic` reads as `ran` does (`dynamic_agree`), and so does its stage B model
/// with any APIC side `l` and the PIC's vector `pic`, whose vLAPIC's registers are none of them.
pub proof fn lemma_dynamic_kept<B: ControlBlock>(
    ran: Record<B>,
    at: Record<B>,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        at == (Record { redo: at.redo, redo_pic: at.redo_pic, ..ran }),
    ensures
        dynamic_agree(held(at, at.limits.features), held(ran, ran.limits.features)),
        dynamic_agree(at.view_b(l, pic).regs, held(ran, ran.limits.features)),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (cr4, xfem, xss) = (reg(name::CR4), reg(name::XFEM), reg(name::XSS));
    lemma_loc(cr4);
    lemma_loc(xfem);
    lemma_loc(xss);
    assert(!vlapic_names().contains(cr4) && !apic_names().contains(cr4));
    assert(!vlapic_names().contains(xfem) && !apic_names().contains(xfem));
    assert(!vlapic_names().contains(xss) && !apic_names().contains(xss));
}

} // verus!
