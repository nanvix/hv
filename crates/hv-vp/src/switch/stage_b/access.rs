// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's access to its vLAPIC, as hv serves it (`child::Accessed`, `apic::access::apply`),
//! is hv-spec's `Exit::Apic` on the VP's model (`Record::view_b`): from a state whose VP the model
//! holds with the record as the access found it and the APIC side that the hold found
//! (`super::side::models`), the vLAPIC allows the hold's result with the model's operand and
//! physical-address width (`exit::vp_apic_allows`), and the step (`exit::apic_served`) leaves the
//! VP as the model holds it with the side that the hold left, as far as the vLAPIC goes
//! (`super::side::models_apic`): its registers of the vLAPIC's names, its pending events and its
//! activity (`lemma_access_b`). An access to the xAPIC page is the MOV that hv decoded, in the code
//! that the VP runs and with the value that a store writes, which the record holds as the model
//! does (`lemma_page_b`). The instruction's completion, which writes the VP's other registers, is
//! hv-spec's `exit::msr_read`, `msr_written`, `msr_refused`, `cr8_read` and `cr8_written`, and
//! `page_loaded` and `page_stored` (`switch::synthetic`, `switch::cr_exit`, `super::page`). A MOV
//! to CR8's operand, as hv reads it, is hv-spec's (`exit::cr8_source`, `lemma_cr8_operand`), since
//! the access is the one that the exit reports (`child::Accessed::named`). The record's limits are
//! its CPUID table's (`vps::policy::spec::limits_ok`), as the run states (`child::accessed`), so
//! its physical-address width is the model's.

use vstd::arithmetic::power2::{lemma_pow2_adds, lemma2_to64, lemma2_to64_rest, pow2};
use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::insn::mov::Mov;
use hv_hwspec::lapic::access::{Apic, Effect, write_allows};
use hv_hwspec::lapic::local::error_allows;
use hv_hwspec::lapic::regs::{Reg as LapicReg, x2apic_reg, xapic_reg};
use hv_hwspec::lapic::timer::Count;
use hv_spec::abi::apic::{
    MSR_APIC_BASE, MSR_TSC_DEADLINE, VERSION, apic_msr, apic_names, apic_of, base, count, deadline,
    irr, timer_clock, vlapic_events, vlapic_names, written_regs,
};
use hv_spec::abi::registers::physical_width;
use hv_spec::abi::{field, reg, reg_value};
use hv_spec::exit as model;
use hv_spec::exit::{
    ApicAccess, ApicResult, apic_allows, apic_events, eoi_broadcast, send_errors, write_errors,
    written_events, wrmsr_value,
};
use hv_spec::prim::{CpuId, ROOT, Regs, VpRef};
use hv_spec::state::{Event, IrqSource, RunState, State, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Reg, Segment};

use super::lemma_view_b_regs;
use super::side::{lemma_apic_of_b, lemma_vlapic_regs_wf, models, models_apic};
use crate::apic::access::Access;
use crate::apic::access::spec::{access_view, applies, page_gpa, side_result};
use crate::apic::history::LocalView;
use crate::apic::regs::spec::side_regs;
use crate::apic::timer::spec::clock_of;
use crate::child::Accessed;
use crate::child::spec::code_mode;
use crate::record::Record;
use crate::root::hvctl::proofs::lemma_gprs;
use crate::root::hvctl::spec::{names_gprs, operand};
use crate::root::spec::edx_eax;
use crate::switch::cr_exit::lemma_cr8_source;
use crate::switch::spec::apic_msr as hv_apic_msr;
use crate::switch::view::lemma_held;
use crate::vps::policy::spec::{lemma_limits_ok, limits_ok};
use crate::vps::regs::spec::segment_bits;

verus! {

/// A write that the vLAPIC with APIC `a` allows (`exit::apic_allows`) keeps its x2APIC ID, which
/// hv-spec's model of a stage B VP holds as `InitialApicId`, and which an access's completion keeps
/// too (`exit::apic_regs`): a change of IA32_APIC_BASE's mode keeps both IDs, a write of
/// IA32_TSC_DEADLINE or CR8 keeps the APIC's registers but the TPR, a register's write, its send
/// and its error interrupt change neither ID, and an xAPIC page's write changes the xAPIC ID at
/// most.
proof fn lemma_written_id(
    a: Apic,
    base: u64,
    deadline: u64,
    count: Count,
    now: nat,
    width: nat,
    op: ApicAccess,
    operand: u64,
    result: ApicResult,
)
    requires
        apic_allows(a, base, deadline, count, now, width, op, operand, result),
        result is Written,
    ensures
        result->apic.x2apic_id == a.x2apic_id,
{
    match op {
        ApicAccess::Write { msr } => if msr != MSR_APIC_BASE && msr != MSR_TSC_DEADLINE {
            lemma_reg_written_id(a, x2apic_reg(VERSION, msr as u32)->0, true, operand, result);
        },
        ApicAccess::Page { index, .. } => if let Some(r) = xapic_reg(VERSION, index as u64) {
            lemma_reg_written_id(a, r, false, operand, result);
        },
        _ => {},
    }
}

/// A write of register `r`, in x2APIC mode if `x2apic` and in xAPIC mode otherwise, with its send
/// errors and its error interrupt (`exit::write_errors`), keeps the x2APIC ID (`lemma_written_id`).
proof fn lemma_reg_written_id(a: Apic, r: LapicReg, x2apic: bool, operand: u64, result: ApicResult)
    requires
        exists|mid: Apic| #[trigger]
            write_allows(a, mid, r, x2apic, operand, result->effect) && write_errors(
                a.ints.errors,
                mid,
                result->effect,
                x2apic,
                result->apic,
            ),
    ensures
        result->apic.x2apic_id == a.x2apic_id,
{
    let mid = choose|mid: Apic| #[trigger]
        write_allows(a, mid, r, x2apic, operand, result->effect) && write_errors(
            a.ints.errors,
            mid,
            result->effect,
            x2apic,
            result->apic,
        );
    assert(mid.x2apic_id == a.x2apic_id);
    if let Effect::Ipi(icr) = result->effect {
        let sent = choose|sent: Apic|
            #![trigger error_allows(mid.ints.errors, sent, result->apic)]
            send_errors(mid, icr, x2apic, sent) && error_allows(
                mid.ints.errors,
                sent,
                result->apic,
            );
        assert(sent.x2apic_id == mid.x2apic_id);
    }
}

/// The pending events that an access leaves (hv-spec's `exit::apic_events`) keep the PIC's event
/// `p` apart from the vLAPIC's: the run page's vector, as the model has it, is no vector of the
/// IRR.
proof fn lemma_events_pic(events: Set<Event>, p: Event, result: ApicResult, v: VpRef)
    requires
        p.source is Pic,
    ensures
        apic_events(events.insert(p), result, v) == apic_events(events, result, v).insert(p),
{
    if result is Written && !eoi_broadcast(result) {
        assert(vlapic_events(events.insert(p)) =~= vlapic_events(events));
        assert(irr(events.insert(p)) =~= irr(events));
        assert(written_events(events.insert(p), result->apic, v) =~= written_events(
            events,
            result->apic,
            v,
        ).insert(p));
    }
    assert(apic_events(events.insert(p), result, v) =~= apic_events(events, result, v).insert(p));
}

/// The value that a stage B VP's WRMSR writes, EDX:EAX, as hv reads it from the VP's record
/// (`root::spec::edx_eax`), is the one that hv-spec reads from the VP's model
/// (`exit::wrmsr_value`): the record holds RAX and RDX as the model has them, below the vLAPIC's
/// names.
pub(crate) proof fn lemma_wrmsr_b<B: ControlBlock>(rec: Record<B>, l: LocalView, pic: Option<u8>)
    ensures
        edx_eax(rec.block.guest()) as int == wrmsr_value(rec.view_b(l, pic).regs),
{
    let v = rec.view_b(l, pic);
    let (rax, rdx) = (name::RAX.0 as nat, name::RDX.0 as nat);
    lemma_view_b_regs(rec, l, pic, rax);
    lemma_view_b_regs(rec, l, pic, rdx);
    lemma_held(rec, v.events, rax);
    lemma_held(rec, v.events, rdx);
    let g = rec.block.guest();
    let (high, low) = (g.reg(Reg::Gpr(2)), g.reg(Reg::Gpr(0)));
    let (h, w) = (high & 0xffff_ffff, low & 0xffff_ffff);
    assert(h == high % 0x1_0000_0000 && w == low % 0x1_0000_0000) by (bit_vector)
        requires
            h == high & 0xffff_ffff,
            w == low & 0xffff_ffff,
    ;
    assert(h < 0x1_0000_0000 && w < 0x1_0000_0000 && ((high & 0xffff_ffff) << 32u64) | (low
        & 0xffff_ffff) == add(mul(h, 0x1_0000_0000), w)) by (bit_vector)
        requires
            h == high & 0xffff_ffff,
            w == low & 0xffff_ffff,
    ;
    assert(add(mul(h, 0x1_0000_0000), w) == h * 0x1_0000_0000 + w);
    lemma2_to64();
}

/// CS.L and CS.D, bits 13 and 14 of CS's attributes, are bits 125 and 126 of its TLFS value, where
/// its fields fit.
proof fn lemma_cs_bits(base: u64, limit: u64, selector: u64, attributes: u64)
    requires
        limit <= 0xffff_ffff,
        selector <= 0xffff,
        attributes <= 0xffff,
    ensures
        (field(segment_bits(base, limit, selector, attributes) as nat, 125, 2) == 1) == (attributes
            & 0x2000 != 0),
        (field(segment_bits(base, limit, selector, attributes) as nat, 126, 2) == 1) == (attributes
            & 0x4000 != 0),
{
    let v = segment_bits(base, limit, selector, attributes);
    lemma2_to64();
    lemma2_to64_rest();
    lemma_pow2_adds(64, 61);
    lemma_pow2_adds(64, 62);
    assert(pow2(64) * pow2(61) == 0x2000_0000_0000_0000_0000_0000_0000_0000 && pow2(64) * pow2(62)
        == 0x4000_0000_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
        requires
            pow2(64) == 0x1_0000_0000_0000_0000,
            pow2(61) == 0x2000_0000_0000_0000,
            pow2(62) == 0x4000_0000_0000_0000,
    ;
    assert(((v / 0x2000_0000_0000_0000_0000_0000_0000_0000u128) % 2 == 1) == (attributes & 0x2000
        != 0) && ((v / 0x4000_0000_0000_0000_0000_0000_0000_0000u128) % 2 == 1) == (attributes
        & 0x4000 != 0)) by (bit_vector)
        requires
            v == (base as u128) | ((limit as u128) << 64u128) | ((selector as u128) << 96u128) | ((
            attributes as u128) << 112u128),
            limit <= 0xffff_ffff,
            selector <= 0xffff,
            attributes <= 0xffff,
    ;
}

/// The code that a stage B VP runs, and the value that its store `mov` writes, as hv reads them
/// from the VP's record (`child::spec::code_mode`, `root::hvctl::spec::operand`), are the ones
/// that hv-spec reads from the VP's model (`exit::code_mode`, `exit::page_operand`): the record
/// holds IA32_EFER, CS and the general registers as the model has them, outside the vLAPIC's
/// names.
proof fn lemma_page_b<B: ControlBlock>(rec: Record<B>, l: LocalView, pic: Option<u8>, mov: Mov)
    requires
        names_gprs(mov),
    ensures
        model::code_mode(rec.view_b(l, pic).regs) == code_mode(rec.block.guest()),
        model::page_operand(rec.view_b(l, pic).regs, mov) == operand(rec.block.guest(), mov),
{
    broadcast use vstd::set_lib::range_set_properties;

    let v = rec.view_b(l, pic);
    let g = rec.block.guest();
    let (efer, cs) = (name::EFER.0 as nat, name::CS.0 as nat);
    assert(!vlapic_names().contains(efer) && !apic_names().contains(efer));
    lemma_view_b_regs(rec, l, pic, cs);
    lemma_held(rec, v.events, efer);
    lemma_held(rec, v.events, cs);
    let c = Segment::Cs;
    rec.block.lemma_regs_fit();
    assert(Reg::Limit(c).fits(g.reg(Reg::Limit(c))));
    assert(Reg::Selector(c).fits(g.reg(Reg::Selector(c))));
    assert(Reg::Attributes(c).fits(g.reg(Reg::Attributes(c))));
    lemma_cs_bits(
        g.reg(Reg::Base(c)),
        g.reg(Reg::Limit(c)),
        g.reg(Reg::Selector(c)),
        g.reg(Reg::Attributes(c)),
    );
    let e = g.reg(Reg::Efer);
    lemma2_to64();
    assert(((e / 0x400) % 2 == 1) == (e & 0x400 != 0)) by (bit_vector);
    if let Mov::Store { src, .. } = mov {
        let n = (name::RAX.0 + src.index) as nat;
        lemma_view_b_regs(rec, l, pic, n);
        lemma_held(rec, v.events, n);
    }
}

/// An MSR that hv serves as one of the APIC's (`switch::spec::apic_msr`) is one that hv-spec's
/// `Exit::Apic` takes (`abi::apic::apic_msr`).
proof fn lemma_apic_msr(msr: u32)
    requires
        hv_apic_msr(msr),
    ensures
        apic_msr(msr as nat),
{
}

/// hv-spec's completion of a vLAPIC access (`exit::apic_regs`) leaves the registers of the
/// vLAPIC's names as the access's result has them: a write's (`abi::apic::written_regs`), or those
/// that the VP held. The completion's own writes are of the VP's other registers.
proof fn lemma_served_names(regs: Regs, op: ApicAccess, result: ApicResult, info: model::ExitInfo)
    ensures
        model::apic_regs(regs, op, result, info).restrict(vlapic_names()) == match result {
            ApicResult::Written { apic, base, deadline, count, .. } => written_regs(
                regs,
                apic,
                base,
                deadline,
                count,
            ).restrict(vlapic_names()),
            _ => regs.restrict(vlapic_names()),
        },
{
    let n = vlapic_names();
    let after = model::apic_regs(regs, op, result, info);
    assert(apic_names().subset_of(n));
    if let ApicResult::Written { apic, base, deadline, count, .. } = result {
        assert(after.restrict(n) =~= written_regs(regs, apic, base, deadline, count).restrict(n));
    } else {
        assert(after.restrict(n) =~= regs.restrict(n));
    }
}

/// A write of the vLAPIC of the model's registers with APIC side `f`, which leaves the side `l`,
/// with the same x2APIC ID and clock, leaves the model's registers with `l`
/// (`abi::apic::written_regs`): it writes every name that the side holds, but the IRR's words,
/// which the events hold, `InitialApicId`, which the side's x2APIC ID gives, and the rate of the
/// timer's clock.
proof fn lemma_rewritten(regs: Regs, f: LocalView, l: LocalView)
    requires
        f.apic.x2apic_id == l.apic.x2apic_id,
        f.rate == l.rate,
    ensures
        written_regs(side_regs(regs, f), l.apic, l.base, l.deadline, l.count) == side_regs(regs, l),
{
    broadcast use vstd::set_lib::range_set_properties;

    assert(!apic_names().contains(reg(name::INITIAL_APIC_ID)));
    assert(written_regs(side_regs(regs, f), l.apic, l.base, l.deadline, l.count) =~= side_regs(
        regs,
        l,
    ));
}

/// The VP that a stage B VP's EOI broadcast stops (`exit::halt_stop`) is the VP that the access
/// left, idle and with no window request: the CPU's root VP, which resumes, is another one.
proof fn lemma_stopped(s: State, cpu: CpuId, vp: Vp, root: Regs)
    requires
        s.running(cpu).partition != ROOT,
    ensures
        model::halt_stop(s, cpu, vp, root).vp(s.running(cpu)) == (Vp {
            run: RunState::Idle,
            window: false,
            ..vp
        }),
{
}

/// The xAPIC register at guest-physical address `gpa`, a multiple of 16 in the page that bits 63:12
/// of IA32_APIC_BASE's `base` give, is at hv-spec's `exit::page_address` of its index.
proof fn lemma_page_address(gpa: u64, base: u64)
    requires
        gpa % 16 == 0,
        gpa / 4096 == base / 4096,
    ensures
        gpa as nat == model::page_address(base, ((gpa % 4096) / 16) as nat),
        (gpa % 4096) / 16 < 256,
{
    assert(gpa == (gpa / 4096) * 4096 + 16 * ((gpa % 4096) / 16)) by (nonlinear_arith)
        requires
            gpa % 16 == 0,
    ;
}

/// Whether the vLAPIC refuses an access with #GP (`exit::apic_allows`' `Fault`) doesn't depend on
/// its APIC registers, its IA32_TSC_DEADLINE, or its timer's count and clock: only on
/// IA32_APIC_BASE, whose mode an x2APIC register's access needs, on the access, its operand and the
/// physical-address width. So a fault is allowed alike before and after a take-back of a delivery
/// (hv-spec's `exit::untake`), which changes only the ISR and the pending events
/// (`lemma_access_b`).
pub proof fn lemma_fault_alike(
    a: Apic,
    b: Apic,
    base: u64,
    d: u64,
    e: u64,
    c: Count,
    k: Count,
    now: nat,
    then: nat,
    width: nat,
    op: ApicAccess,
    operand: u64,
)
    ensures
        apic_allows(a, base, d, c, now, width, op, operand, ApicResult::Fault) == apic_allows(
            b,
            base,
            e,
            k,
            then,
            width,
            op,
            operand,
            ApicResult::Fault,
        ),
{
}

/// A stage B VP's access `a` by CR8, which its exit is (`Accessed::named`), names one of the 16
/// general registers, the one that the exit's report gives hv-spec (`exit::cr8_gpr`).
pub proof fn lemma_cr8_named<B: ControlBlock>(a: Accessed<B>)
    requires
        a.ok(),
        a.named(),
        a.access is Cr8Read || a.access is Cr8Write,
    ensures
        a.gpr < 16,
        model::cr8_gpr(a.rec.block.exit_report()) == a.gpr as nat,
{
    let q = field(a.rec.block.exit_report().qualification, 0, pow2(64)) as u64;
    assert(a.info.exit matches hv_virt::exit::Exit::CrAccess { cr: 8, .. });
    assert(hv_hwspec::vmx::exit_info::cr_access(q).gpr == a.gpr);
    assert((q & ((0xffff_ffff_ffff_ffffu64 >> 52u64) & (0xffff_ffff_ffff_ffffu64 << 8u64))) >> 8u64
        < 16) by (bit_vector);
}

/// A stage B VP's MOV to CR8 in access `a`, which its exit is (`Accessed::named`), writes the
/// operand that hv read by hv-spec's `exit::cr8_source` of the registers of VP `a.vp` in state `s`,
/// which the model holds with the record as the access found it (`models`), for exit report `info`.
proof fn lemma_cr8_operand<B: ControlBlock>(
    s: State,
    info: model::ExitInfo,
    a: Accessed<B>,
    pic: Option<u8>,
)
    requires
        a.ok(),
        a.named(),
        a.found.value() is Some,
        models(s.vp(a.vp), a.rec, a.found.value()->Some_0, pic),
        info == a.rec.block.exit_report(),
    ensures
        a.access is Cr8Write ==> a.operand == model::cr8_source(s.vp(a.vp).regs, info),
{
    if a.access is Cr8Write {
        lemma_cr8_named(a);
        lemma_cr8_source(a.rec, a.found.value()->Some_0, pic, a.gpr, info);
    }
}

/// A stage B VP's access to its vLAPIC, which its run served as `a` says (`child::Accessed::ok`)
/// from APIC side `f`, the side that its hold found, and left as side `l`, is hv-spec's
/// `Exit::Apic` with the access and the hold's result, in any state `s` whose VP `v`, which CPU
/// `cpu` runs, the model holds with the record as the access found it and `f` (`models`), with any
/// PIC vector `pic`, given that the access is the one that the exit is, which `info` reports
/// (`child::Accessed::named`), so that a MOV to CR8's operand, as hv read it, is the one that
/// hv-spec reads (`exit::cr8_source`, `lemma_cr8_operand`), that the record's limits are its
/// CPUID table's (`vps::policy::spec::limits_ok`), as the run states (`child::accessed`), and
/// that an access to the xAPIC page is the exit's, at an address that the VP's partition doesn't
/// map for the MOV. An access to the xAPIC page that the vLAPIC doesn't claim
/// (`Outcome::Unclaimed`) isn't an `Exit::Apic`. The vLAPIC allows the result with the model's
/// operand and physical-address width, and with the timer's clock at the root's TSC that the access
/// read (`exit::vp_apic_allows`), and the step leaves VP `v` as the model holds it with `l`, as far
/// as the vLAPIC goes (`models_apic`). An access whose hold found no APIC side (`Outcome::Gone`)
/// ends the run as hv's own return instead, with the VP as it was.
///
/// hv's order differs in one place from the placement that hv-spec's `exit::untake` describes: the
/// access's hold comes before the take-backs (`apic::untake`) that its exit's handling makes, while
/// `exit::untake` places `Step::Untake` right before the exit's step. hv's order is still a run of
/// the model, since the step relation doesn't order the two (`system::next`), and of its placement,
/// `exit::untake` needs only the VP still running on the CPU: its other conditions, a permitted
/// source and, for the PIC's event, `pic_lone`, don't depend on it. Only an access that faults
/// gives anything back, since its #GP goes first, and a fault keeps the VP running and writes none
/// of the vLAPIC's names or its events. After any other access, the run gives nothing back: its
/// exit is an instruction's, which interrupts no delivery (VMX's IDT-vectoring information and
/// SVM's EXITINTINFO are valid only for an exit during an event's delivery), and with none
/// interrupted, `child::keep` keeps the delivery that the entry held. Putting the take-back first
/// instead would also need `exit::cr8_source` and `exit::msr_refused` not to read the vLAPIC's
/// names that the take-back changes, which they don't: the one reads a general register and 64-bit
/// mode, and the other none; the vLAPIC's own state doesn't decide a fault (`lemma_fault_alike`).
pub proof fn lemma_access_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    info: model::ExitInfo,
    a: Accessed<B>,
    pic: Option<u8>,
)
    requires
        a.ok(),
        a.found.value() is Some,
        s.cpus.contains_key(cpu),
        s.running(cpu) == a.vp,
        a.vp.partition != ROOT,
        s.partitions[a.vp.partition].apic,
        models(s.vp(a.vp), a.rec, a.found.value()->Some_0, pic),
        limits_ok(a.rec.table(), a.rec.limits),
        !(a.outcome is Unclaimed),
        a.named(),
        info == a.rec.block.exit_report(),
        a.op matches ApicAccess::Page { mov, .. } ==> {
            let (gpa, m) = (info.guest_physical_address, s.aspace(a.vp.partition));
            &&& gpa == page_gpa(a.access)
            &&& !(m.contains_key(gpa / 4096) && model::mov_rights(mov).within(m[gpa / 4096].perms))
        },
    ensures
        ({
            let l = a.left.value()->Some_0;
            let op = a.op;
            let result = side_result(a.outcome, l);
            let step = model::Exit::Apic { op, result, tsc: a.tsc as nat };
            let post = model::apic_served(s, cpu, step, op, result, info);
            &&& model::vp_apic_allows(s.vp(a.vp), op, result, info, a.tsc as nat)
            &&& model::exit(s, post, cpu, step, info)
            &&& models_apic(post.vp(a.vp), a.rec, l, pic)
        }),
{
    let (v, x, rec) = (a.vp, s.vp(a.vp), a.rec);
    let (f, l) = (a.found.value()->Some_0, a.left.value()->Some_0);
    let op = a.op;
    let result = side_result(a.outcome, l);
    let (c, now) = (f.count, clock_of(f.rate, a.tsc));
    let step = model::Exit::Apic { op, result, tsc: a.tsc as nat };
    let post = model::apic_served(s, cpu, step, op, result, info);
    let regs = rec.view(x.events).regs;
    lemma_limits_ok(rec.table(), rec.limits);
    assert(rec.limits.physical as nat == physical_width(x.cpuid));
    reveal(applies);
    lemma_vlapic_regs_wf(f);
    lemma_apic_of_b(rec, f, pic);
    assert(apic_of(x) == f.apic && base(x.regs) == f.base && deadline(x.regs) == f.deadline);
    assert(count(x.regs) == c && timer_clock(x.regs, a.tsc as nat) == now);
    if !(a.access is Cr8Write) {
        lemma_wrmsr_b(rec, f, pic);
    }
    lemma_cr8_operand(s, info, a, pic);
    if let ApicAccess::Page { index, mov, len, insn } = op {
        let g = rec.block.guest();
        lemma_gprs(code_mode(g), insn, mov, len);
        lemma_page_b(rec, f, pic, mov);
        lemma_page_address(page_gpa(a.access), f.base);
        assert(apic_allows(
            f.apic,
            f.base,
            f.deadline,
            c,
            now,
            a.width as nat,
            op,
            a.operand,
            result,
        ) == apic_allows(
            f.apic,
            f.base,
            f.deadline,
            c,
            now,
            a.width as nat,
            access_view(a.access),
            a.operand,
            result,
        ));
    }
    assert(model::vp_apic_allows(x, op, result, info, a.tsc as nat));
    match a.access {
        Access::Read(msr) => lemma_apic_msr(msr),
        Access::Write(msr) => lemma_apic_msr(msr),
        _ => {},
    }
    assert(model::exit(s, post, cpu, step, info));
    let after = Vp {
        regs: model::apic_regs(x.regs, op, result, info),
        events: apic_events(x.events, result, v),
        ..x
    };
    let m = rec.view_b(l, pic);
    lemma_served_names(x.regs, op, result, info);
    assert(x.regs == side_regs(regs, f));
    if a.outcome is Written {
        let width = a.width as nat;
        lemma_written_id(f.apic, f.base, f.deadline, c, now, width, op, a.operand, result);
        lemma_rewritten(regs, f, l);
    }
    assert(m.regs == side_regs(regs, l));
    assert(after.regs.restrict(vlapic_names()) == m.regs.restrict(vlapic_names()));
    if let Some(p) = pic {
        lemma_events_pic(f.events, Event { source: IrqSource::Pic, vector: p as nat }, result, v);
    }
    assert(after.events == m.events);
    if eoi_broadcast(result) {
        let root = s.vp(VpRef { partition: ROOT, index: cpu }).regs;
        let len = s.cpus[cpu].mode->vmcall_len;
        lemma_stopped(s, cpu, after, model::dispatch_return(root, v, step, info, after.regs, len));
    }
}

} // verus!
