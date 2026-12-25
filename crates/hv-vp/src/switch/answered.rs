// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's run that answers an exit itself with the registers of an hv-spec step of its own, as
//! `child::Exited::answered` says, leaves the record with the registers that the step gives (T7,
//! #2774): the premise of `own::lemma_answered_a` and `lemma_answered_b`, and of
//! `flushed::lemma_flushed_a` and `lemma_flushed_b`. The VP runs to the exit with the registers of
//! the record that the exit left (`Exited::at`), as for the exits that hv forwards
//! (`super::exited`), its view's in stage A and its model's in stage B. From there:
//! - CPUID's results are hv-spec's `cpuid_result` (`cpuid::lemma_cpuid_return`);
//! - an RDMSR of a synthetic MSR reads EDX:EAX's value (`synthetic::lemma_msr_read`), and a WRMSR
//!   completes or is refused with #GP(0) (`lemma_msr_written`, `lemma_msr_refused`);
//! - a call that fails returns at once (`fast::lemma_fast_return`), and a flush returns its reps
//!   with success once its `FlushDone` comes (`lemma_flush_regs`).
//!
//! These rest on narrower premises, which hv's handlers don't state of the model (`answered_as`):
//! that hv's exit is the model's, that what hv read of the host to answer a synthetic MSR is the
//! model's (`read_as`), on the word of hv's DispatchVp glue, from which an RDMSR reads the model's
//! value and hv refuses exactly the WRMSRs that the model refuses, and that the input and XMMs
//! that hv read for a call are the model's input and the ones that `leave` saves (`saved`), from
//! which the call that hv decodes is hv-spec's `child_call` of the VP's registers
//! (`lemma_decoded`). The run states that a child's IA32_DEBUGCTL is 0 and that hv owns no CR0.PE
//! (`record::spec::child_guest`, `child::handled_itself`), and that the call's other registers
//! are the block's (`call::spec::of_guest`). The steps while hv waits for a flush's targets keep
//! its reps, and a stage A caller's registers (`hv_spec::system::keeps_wait`); a stage B flush
//! adds that the caller's registers at the call and at the wait's end are the record's as the
//! exit left it, which receipts may change (`lemma_flush_regs`).

use vstd::prelude::*;

use hv_abi_verus::hypercall::status;
use hv_abi_verus::register::register_name as name;
use hv_partition::ports::vps::TSC;
use hv_spec::abi::apic::{apic_names, vlapic_names};
use hv_spec::abi::decode::vp::{known_register, xmm};
use hv_spec::abi::{reg, reg_value};
use hv_spec::prim::Regs;
use vstd::arithmetic::div_mod::{lemma_add_mod_noop, lemma_mod_twice};

use hv_abi_verus::policy::{
    HYPERCALL_PAGE_MSRS, MSR_GUEST_OS_ID, MSR_HYPERCALL, MSR_REFERENCE_TSC, MSR_TIME_REF_COUNT,
    MSR_TSC_FREQUENCY, MSR_VP_INDEX,
};
use hv_spec::abi::U64_RANGE;
use hv_spec::abi::child;
use hv_spec::exit::flush::{ChildCall, child_call};
use hv_spec::exit::time::{guest_tsc, scale, scaled, time_exit, time_value, tsc_page_write_valid};
use hv_spec::exit::{Exit, ExitInfo as Report, cpuid_result, exit, page_exit, page_write_valid};
use hv_spec::hypercall::fast_path::page_msrs;
use hv_spec::hypercall::partition::tsc_offset_property;
use hv_spec::prim::{CpuId, ROOT, VpRef};
use hv_spec::state::{Event, State};
use hv_spec::system::Step;
use hv_virt::block::ControlBlock;
use hv_virt::exit::Exit as HvExit;
use hv_virt::guest::Reg;

use crate::apic::history::LocalView;
use crate::apic::regs::spec::side_regs;
use crate::child::call::CallRegs;
use crate::child::call::flush::Call;
use crate::child::call::proofs::{lemma_call_agrees, lemma_model};
use crate::child::call::spec::{agrees, model, models, of_guest, returns};
use crate::child::spec::{call_answered, cpuid_answered, msr_answered, synthetic_msr};
use crate::child::{Exited, HostRead, refused};
use crate::exits::cpuid::child_cpuid;
use crate::record::Record;
use crate::record::spec::child_guest;
use crate::root::spec::edx_eax;
use crate::switch::cpuid::{
    dynamic_agree, lemma_child_cpuid, lemma_cpuid_return, lemma_dynamic_kept,
};
use crate::switch::exited::{lemma_held_saved, reports};
use crate::switch::fast::lemma_fast_return;
use crate::switch::flushed::{flush_run, lemma_flush_returns};
use crate::switch::msr_exit::lemma_value;
use crate::switch::stage_b::hlt::lemma_long_mode_held;
use crate::switch::stage_b::lemma_view_b_regs;
use crate::switch::synthetic::{lemma_msr_read, lemma_msr_refused, lemma_msr_written};
use crate::switch::view::lemma_held;
use crate::vps::regs::proofs::lemma_loc;
use crate::vps::regs::spec::{area, at as placed_value, held, loc, xmm_bits};

verus! {

/// The status and reps that hv-spec's call `call` returns: a flush's reps with success, or a
/// failed call's status and reps.
pub open spec fn call_return(call: ChildCall) -> (nat, nat) {
    match call {
        ChildCall::Flush { reps, .. } => (status::SUCCESS.0 as nat, reps),
        ChildCall::Failed { status: st, reps } => (st, reps),
    }
}

/// The model's exit `x` of child VP `v` in `s` is the one that hv answered, as `exited` says, with
/// the call registers `served` and what hv read of the host for a synthetic MSR, `read`, and hv's
/// answer is the one that the model's step takes: CPUID's leaf and subleaf are EAX and ECX; what hv
/// read of the host to answer a synthetic MSR is the model's (`read_as`), so an RDMSR reads the
/// model's value, and hv refuses exactly the WRMSRs that the model refuses (`lemma_own_msr`); and
/// the input that hv read for a call is the model's, and the XMMs that it read for it
/// (`Host::xmm`) are the ones that `exited`'s record holds, as `Host::leave` saves them (`saved`),
/// so that the call that hv decoded is hv-spec's `child_call` of the VP's registers
/// (`lemma_own_call`).
pub open spec fn answered_as<B: ControlBlock>(
    s: State,
    v: VpRef,
    x: Exit,
    exited: Exited<B>,
    served: Option<CallRegs>,
    read: HostRead,
) -> bool {
    let g = exited.ran.block.guest();
    match (exited.info.exit, x) {
        (HvExit::Cpuid, Exit::Cpuid { leaf, subleaf }) => {
            &&& leaf == (g.reg(Reg::Gpr(0)) & 0xffff_ffff) as nat
            &&& subleaf == (g.reg(Reg::Gpr(1)) & 0xffff_ffff) as nat
        },
        (HvExit::Msr { msr, write }, Exit::Msr { msr: n, write: w, tsc }) => {
            &&& n == msr as nat && w == write && synthetic_msr(msr)
            &&& read_as(s, v, msr, write, tsc, edx_eax(g), read)
        },
        (HvExit::Hypercall, Exit::FastCall { input }) => served matches Some(r) && read.input
            == input && forall|k: int|
            0 <= k < 6 ==> #[trigger] r.xmm[k] == xmm_bits(area(exited.ran), k),
        _ => false,
    }
}

/// `exited` with the XSAVE area of record `left` in both its records: as `Host::leave` saves the
/// VP's, which the CPU holds while the VP runs, rather than the run's records. `answered_as` takes
/// the XMMs that hv read for a call from it. The switched MSRs stay the run's: no call reads them,
/// and hv answers CPUID from the record's IA32_XSS (`exits::cpuid::child_cpuid`), which is never
/// old there, since a child's accesses to it exit. The others, KERNEL_GS_BASE for one, can be old
/// in the record during a run, but no answer reads them and no premise ties them to the CPU's, so
/// `env::run` can give them the values that `leave` saves in the VP's last stretch.
pub open spec fn saved<B: ControlBlock>(exited: Exited<B>, left: Record<B>) -> Exited<B> {
    Exited {
        ran: Record { xsave_perm: left.xsave_perm, ..exited.ran },
        rec: Record { xsave_perm: left.xsave_perm, ..exited.rec },
        ..exited
    }
}

/// What `lemma_own_regs` and `lemma_flush_regs` take of `exited` but `answered_as` holds as well
/// with the XSAVE area that `Host::leave` saves (`saved`), for every step of the VP's own: the run
/// answered the exit, the child's guest is as `child_guest` says, and the report and CPUID table
/// are the same.
pub proof fn lemma_saved<B: ControlBlock>(
    exited: Exited<B>,
    left: Record<B>,
    served: Option<CallRegs>,
    read: HostRead,
)
    requires
        exited.answered(served, read),
        child_guest(exited.ran),
    ensures
        ({
            let x = saved(exited, left);
            &&& x.answered(served, read)
            &&& child_guest(x.ran)
            &&& x.info == exited.info
            &&& x.ran.view(Set::<Event>::empty()).cpuid == exited.ran.view(
                Set::<Event>::empty(),
            ).cpuid
        }),
{
    reveal(Exited::answered);
    let (x, g) = (saved(exited, left), exited.ran.block.guest());
    assert(x.at() == Record { xsave_perm: left.xsave_perm, ..exited.at() });
    if exited.info.exit is Cpuid {
        let (a, c) = (g.reg(Reg::Gpr(0)) as u32 as nat, g.reg(Reg::Gpr(1)) as u32 as nat);
        lemma_area_cpuid(x.ran, exited.ran, a, c);
    }
}

/// Records `a` and `b`, which differ only in their XSAVE area, answer CPUID alike
/// (`exits::cpuid::child_cpuid`): `abi::cpuid::dynamic` reads none of the area's registers.
proof fn lemma_area_cpuid<B: ControlBlock>(a: Record<B>, b: Record<B>, leaf: nat, subleaf: nat)
    requires
        a == (Record { xsave_perm: a.xsave_perm, ..b }),
    ensures
        child_cpuid(a, leaf, subleaf) == child_cpuid(b, leaf, subleaf),
{
    let (cr4, xfem, xss) = (reg(name::CR4), reg(name::XFEM), reg(name::XSS));
    lemma_loc(cr4);
    lemma_loc(xfem);
    lemma_loc(xss);
    let e = Set::<Event>::empty();
    assert(a.view(e).regs == held(a, a.limits.features));
    assert(b.view(e).regs == held(b, b.limits.features));
    assert(dynamic_agree(a.view(e).regs, b.view(e).regs));
    assert(a.view(e).cpuid == b.view(e).cpuid);
}

/// What hv read of the host to answer VP `v`'s RDMSR or WRMSR (`write`) of the synthetic MSR `msr`
/// in `s`, at host TSC `tsc`, of EDX:EAX's `value`, is the model's, as hv's DispatchVp glue says of
/// the host (docs/TRUSTED.md): for an MSR that places a page, an RDMSR reads the partition's value
/// (`Host::page_read`), and the partition takes `value` exactly where hv-spec does
/// (`Host::page_msr`; `page_write_valid`, `time::tsc_page_write_valid`); for one that the guest
/// only reads, the VP's index, the host's TSC, the partition's TSC offset, modulo 2^64, and the
/// TSC's frequency are the model's.
pub open spec fn read_as(
    s: State,
    v: VpRef,
    msr: u32,
    write: bool,
    tsc: nat,
    value: u64,
    read: HostRead,
) -> bool {
    let part = s.partitions[v.partition];
    let page = part.hypercall_page;
    if msr == MSR_GUEST_OS_ID || msr == MSR_HYPERCALL || msr == MSR_REFERENCE_TSC {
        if !write {
            read.value as nat == if msr == MSR_GUEST_OS_ID {
                page.guest_os_id
            } else if msr == MSR_HYPERCALL {
                page.msr
            } else {
                page.reference_tsc
            }
        } else {
            read.took == if msr == MSR_GUEST_OS_ID {
                true
            } else if msr == MSR_HYPERCALL {
                page_write_valid(part, value as nat)
            } else {
                tsc_page_write_valid(part, value as nat)
            }
        }
    } else {
        &&& read.vp as nat == v.index
        &&& read.tsc as nat == tsc
        &&& read.offset as int == part.props[tsc_offset_property()] % (U64_RANGE as int)
        &&& read.hz as nat == s.platform.tsc_frequency
    }
}

/// hv's value for an RDMSR of `msr`, one that the guest only reads, from the VP's index, the
/// host's TSC, the partition's TSC offset and the TSC's frequency that it read (`read_only_value`),
/// is hv-spec's `time_value` where those are the model's (`read_as`).
proof fn lemma_time_value(s: State, v: VpRef, msr: u32, tsc: nat, read: HostRead)
    requires
        msr == MSR_VP_INDEX || msr == MSR_TSC_FREQUENCY || msr == MSR_TIME_REF_COUNT,
        read_as(s, v, msr, false, tsc, 0, read),
    ensures
        read.value_of(msr) as nat == time_value(s, v, msr as nat, tsc),
{
    if msr == MSR_TIME_REF_COUNT {
        let (r, p) = (U64_RANGE as int, s.partitions[v.partition].props[tsc_offset_property()]);
        lemma_add_mod_noop(tsc as int, p, r);
        lemma_add_mod_noop(tsc as int, p % r, r);
        lemma_mod_twice(p, r);
        let t = guest_tsc(s.partitions[v.partition], tsc);
        let k = scale(s.platform.tsc_frequency);
        assert(t == (tsc + read.offset as nat) % U64_RANGE);
        assert(scaled(t, k) < U64_RANGE) by (nonlinear_arith)
            requires
                t < U64_RANGE,
                k < U64_RANGE,
        ;
    }
}

/// hv's answer to CPUID, from record `exited.at()` to `exited.rec`, is hv-spec's `cpuid_return`
/// of the results that the model's step for exit `x` reads in `s`.
proof fn lemma_cpuid_regs<B: ControlBlock>(
    s: State,
    v: VpRef,
    leaf: nat,
    subleaf: nat,
    m: Report,
    exited: Exited<B>,
    served: Option<CallRegs>,
    read: HostRead,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        v.partition != ROOT,
        exited.answered(served, read),
        reports(exited.info, m),
        child_guest(exited.ran),
        answered_as(s, v, Exit::Cpuid { leaf, subleaf }, exited, served, read),
        s.vp(v).cpuid == exited.ran.view(Set::<Event>::empty()).cpuid,
        s.vp(v).regs == held(exited.at(), exited.at().limits.features) || s.vp(v).regs
            == exited.at().view_b(l, pic).regs,
    ensures
        ({
            let (at, rec) = (exited.at(), exited.rec);
            let r = cpuid_result(s, v, leaf, subleaf);
            &&& held(rec, rec.limits.features) == hv_spec::exit::cpuid_return(
                held(at, at.limits.features),
                r,
                m,
            )
            &&& rec.view_b(l, pic).regs == hv_spec::exit::cpuid_return(at.view_b(l, pic).regs, r, m)
        }),
{
    let (ran, at, rec, len) = (exited.ran, exited.at(), exited.rec, exited.info.insn_len);
    let g = ran.block.guest();
    let (a, c) = (g.reg(Reg::Gpr(0)), g.reg(Reg::Gpr(1)));
    reveal(Exited::answered);
    lemma_held_saved(at, exited.info, exited.held, m);
    assert(a as u32 as u64 == a & 0xffff_ffff) by (bit_vector);
    assert(c as u32 as u64 == c & 0xffff_ffff) by (bit_vector);
    lemma_dynamic_kept(ran, at, l, pic);
    lemma_child_cpuid(ran, s, v, leaf, subleaf);
    let mid = choose|mid: B| #[trigger]
        cpuid_answered(
            ran.block,
            mid,
            rec.block,
            child_cpuid(ran, a as u32 as nat, c as u32 as nat),
            len,
        );
    let r = cpuid_result(s, v, leaf, subleaf);
    lemma_cpuid_return(at, Record { block: mid, ..at }, rec, r, len, m, l, pic);
}

/// hv's answer to an access to a synthetic MSR, from record `exited.at()` to `exited.rec`, from
/// what it read of the host, `read`: an RDMSR is hv-spec's `msr_read` of `read`'s value, and a
/// WRMSR is `msr_written` where the partition took the value, and `msr_refused` otherwise.
proof fn lemma_msr_regs<B: ControlBlock>(
    exited: Exited<B>,
    served: Option<CallRegs>,
    read: HostRead,
    msr: u32,
    write: bool,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        exited.info.exit == (HvExit::Msr { msr, write }),
        synthetic_msr(msr),
        exited.answered(served, read),
        reports(exited.info, m),
        child_guest(exited.ran),
    ensures
        ({
            let (at, rec) = (exited.at(), exited.rec);
            let (h, b) = (held(at, at.limits.features), at.view_b(l, pic).regs);
            let (hr, br) = (held(rec, rec.limits.features), rec.view_b(l, pic).regs);
            let value = read.value_of(msr) as nat;
            if !write {
                hr == hv_spec::exit::msr_read(h, value, m) && br == hv_spec::exit::msr_read(
                    b,
                    value,
                    m,
                )
            } else if !read.takes(msr) {
                hr == hv_spec::exit::msr_refused(h, m) && br == hv_spec::exit::msr_refused(b, m)
            } else {
                hr == hv_spec::exit::msr_written(h, m) && br == hv_spec::exit::msr_written(b, m)
            }
        }),
{
    let (ran, at, rec, len) = (exited.ran, exited.at(), exited.rec, exited.info.insn_len);
    reveal(Exited::answered);
    lemma_held_saved(at, exited.info, exited.held, m);
    if !write {
        let v = read.value_of(msr);
        let mid = choose|mid: B| #[trigger] msr_answered(ran.block, mid, rec.block, v, len);
        lemma_msr_read(at, Record { block: mid, ..at }, rec, v, len, m, l, pic);
    } else if !read.takes(msr) {
        lemma_msr_refused(at, rec, m, l, pic);
    } else {
        lemma_msr_written(at, rec, len, m, l, pic);
    }
}

/// hv's return from the call that it served with registers `r`, from record `exited.at()` to
/// `exited.rec`, is hv-spec's `fast_return` of the status and reps of the call that it decoded,
/// `child::call` of `r` and the input that it read (`child::spec::call_returned`), for a report
/// `m` of the VMCALL.
proof fn lemma_call_regs<B: ControlBlock>(
    exited: Exited<B>,
    r: CallRegs,
    read: HostRead,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        exited.info.exit is Hypercall,
        exited.answered(Some(r), read),
        m.instruction_length == exited.info.insn_len as nat,
        child_guest(exited.ran),
    ensures
        ({
            let (at, rec) = (exited.at(), exited.rec);
            let (st, reps) = call_return(child::call(model(r), read.input));
            &&& held(rec, rec.limits.features) == hv_spec::exit::flush::fast_return(
                held(at, at.limits.features),
                st,
                reps,
                m,
            )
            &&& rec.view_b(l, pic).regs == hv_spec::exit::flush::fast_return(
                at.view_b(l, pic).regs,
                st,
                reps,
                m,
            )
        }),
{
    let (at, rec, len) = (exited.at(), exited.rec, exited.info.insn_len);
    let (ran_b, rec_b) = (exited.ran.block, rec.block);
    reveal(Exited::answered);
    let input = read.input;
    let (c, mid) = choose|c: Call, mid: B|
        #![trigger models(c, child::call(model(r), input)), call_answered(ran_b, mid, rec_b, returns(c).0, returns(c).1, len)]
        {
            &&& models(c, child::call(model(r), input))
            &&& call_answered(ran_b, mid, rec_b, returns(c).0, returns(c).1, len)
        };
    let (st, reps) = returns(c);
    lemma_fast_return(at, Record { block: mid, ..at }, rec, st, reps, len, m, l, pic);
    assert(call_return(child::call(model(r), input)) == (st as nat, reps as nat));
}

/// The registers of the child's VMCALL from record `at`, `r`, whose XMMs are the ones that `at`'s
/// XSAVE area holds, are what `at` holds (`call::spec::agrees`): its view's, and its stage B
/// model's with any APIC side `l` and the PIC's vector `pic`, whose vLAPIC holds none of them.
proof fn lemma_held_agrees<B: ControlBlock>(
    at: Record<B>,
    r: CallRegs,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        r == of_guest(at.block.guest(), r.xmm),
        forall|k: int| 0 <= k < 6 ==> #[trigger] r.xmm[k] == xmm_bits(area(at), k),
    ensures
        agrees(r, held(at, at.limits.features)),
        agrees(r, at.view_b(l, pic).regs),
{
    let (regs, w) = (held(at, at.limits.features), at.view_b(l, pic).regs);
    lemma_long_mode_held(at);
    lemma_held_view(at, l, pic, name::RAX.0 as nat);
    lemma_held_view(at, l, pic, name::RBX.0 as nat);
    lemma_held_view(at, l, pic, name::RCX.0 as nat);
    lemma_held_view(at, l, pic, name::RDX.0 as nat);
    lemma_held_view(at, l, pic, name::RSI.0 as nat);
    lemma_held_view(at, l, pic, name::RDI.0 as nat);
    lemma_held_view(at, l, pic, name::R8.0 as nat);
    lemma_held_view(at, l, pic, name::CS.0 as nat);
    assert forall|k: nat| k < 6 implies #[trigger] reg_value(regs, xmm(k)) == r.xmm[k as int] as int
        && reg_value(w, xmm(k)) == reg_value(regs, xmm(k)) by {
        lemma_held_view(at, l, pic, xmm(k));
    }
    lemma_efer_view(regs, l);
}

/// Record `rec` holds its register `n`, below 80000H, in its view and its stage B model alike.
proof fn lemma_held_view<B: ControlBlock>(rec: Record<B>, l: LocalView, pic: Option<u8>, n: nat)
    requires
        known_register(n),
        n != TSC,
        n < 0x8_0000,
    ensures
        reg_value(held(rec, rec.limits.features), n) == placed_value(rec, loc(n)),
        reg_value(rec.view_b(l, pic).regs, n) == placed_value(rec, loc(n)),
{
    lemma_held(rec, rec.view_b(l, pic).events, n);
    lemma_view_b_regs(rec, l, pic, n);
}

/// `Record::view_b`'s writes of APIC side `l` over registers `regs` keep IA32_EFER, which isn't
/// the vLAPIC's.
proof fn lemma_efer_view(regs: Regs, l: LocalView)
    ensures
        reg_value(side_regs(regs, l), reg(name::EFER)) == reg_value(regs, reg(name::EFER)),
{
    broadcast use vstd::set_lib::range_set_properties;

    let efer = reg(name::EFER);
    assert(name::EFER.0 == 0x8_0001 && name::INITIAL_APIC_ID.0 == 0x8_000c) by (compute_only);
    assert(!vlapic_names().contains(efer) && !apic_names().contains(efer));
}

/// A VP's run that answered exit `x` itself, as `exited` says (`child::Exited::answered`), with
/// the call registers `served`, where hv-spec's step for it from `s` to `t` is CPUID, an access to
/// a synthetic MSR, or a call that fails, from the registers that the record holds as the exit
/// left it (`Exited::at`): the record then holds the registers that the step gives, its view's in
/// stage A, and its model's in stage B with any APIC side `l` and the PIC's vector `pic`, which
/// `own::lemma_answered_a` and `lemma_answered_b` take. hv's answer is the model's
/// (`answered_as`).
pub proof fn lemma_own_regs<B: ControlBlock>(
    s: State,
    t: State,
    cpu: CpuId,
    x: Exit,
    m: Report,
    exited: Exited<B>,
    served: Option<CallRegs>,
    read: HostRead,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        exit(s, t, cpu, x, m),
        s.running(cpu).partition != ROOT,
        x is Cpuid || x is Msr || x is FastCall,
        x matches Exit::FastCall { input } ==> child_call(
            s.vp(s.running(cpu)).regs,
            input,
        ) is Failed,
        exited.answered(served, read),
        reports(exited.info, m),
        child_guest(exited.ran),
        answered_as(s, s.running(cpu), x, exited, served, read),
        s.vp(s.running(cpu)).cpuid == exited.ran.view(Set::<Event>::empty()).cpuid,
    ensures
        ({
            let (v, at, rec) = (s.running(cpu), exited.at(), exited.rec);
            &&& s.vp(v).regs == held(at, at.limits.features) ==> t.vp(v).regs == held(
                rec,
                rec.limits.features,
            )
            &&& s.vp(v).regs == at.view_b(l, pic).regs ==> t.vp(v).regs == rec.view_b(l, pic).regs
        }),
{
    let (v, at) = (s.running(cpu), exited.at());
    let regs = s.vp(v).regs;
    if regs == held(at, at.limits.features) || regs == at.view_b(l, pic).regs {
        match x {
            Exit::Cpuid { leaf, subleaf } => {
                lemma_cpuid_regs(s, v, leaf, subleaf, m, exited, served, read, l, pic);
            },
            Exit::Msr { msr, write, tsc } => {
                lemma_own_msr(s, t, cpu, msr, write, tsc, m, exited, served, read, l, pic);
            },
            Exit::FastCall { input } => {
                lemma_own_call(s, t, cpu, input, m, exited, served, read, l, pic);
            },
            _ => {},
        }
    }
}

/// `lemma_own_regs` for an access to a synthetic MSR: hv-spec's `page_access` or `time_access`.
proof fn lemma_own_msr<B: ControlBlock>(
    s: State,
    t: State,
    cpu: CpuId,
    n: nat,
    w: bool,
    tsc: nat,
    m: Report,
    exited: Exited<B>,
    served: Option<CallRegs>,
    read: HostRead,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        exit(s, t, cpu, Exit::Msr { msr: n, write: w, tsc }, m),
        s.running(cpu).partition != ROOT,
        exited.answered(served, read),
        reports(exited.info, m),
        child_guest(exited.ran),
        answered_as(s, s.running(cpu), Exit::Msr { msr: n, write: w, tsc }, exited, served, read),
    ensures
        ({
            let (v, at, rec) = (s.running(cpu), exited.at(), exited.rec);
            &&& s.vp(v).regs == held(at, at.limits.features) ==> t.vp(v).regs == held(
                rec,
                rec.limits.features,
            )
            &&& s.vp(v).regs == at.view_b(l, pic).regs ==> t.vp(v).regs == rec.view_b(l, pic).regs
        }),
{
    let (v, at) = (s.running(cpu), exited.at());
    let x = Exit::Msr { msr: n, write: w, tsc };
    if let HvExit::Msr { msr, write } = exited.info.exit {
        lemma_msr_regs(exited, served, read, msr, write, m, l, pic);
        lemma_value(at, l, pic);
        if !write && msr != MSR_GUEST_OS_ID && msr != MSR_HYPERCALL && msr != MSR_REFERENCE_TSC {
            lemma_time_value(s, v, msr, tsc, read);
        }
        lemma_synthetic_step(v, msr, write, tsc);
    }
}

/// A child's access to a synthetic MSR has a step of its own in hv-spec: the hypercall page's
/// (`page_exit`), or the VP index's and reference time's (`time_exit`).
pub(super) proof fn lemma_synthetic_step(v: VpRef, msr: u32, write: bool, tsc: nat)
    requires
        v.partition != ROOT,
        synthetic_msr(msr),
    ensures
        ({
            let x = Exit::Msr { msr: msr as nat, write, tsc };
            page_exit(v, x) || time_exit(v, x)
        }),
{
    let page = HYPERCALL_PAGE_MSRS@.map_values(|m: u32| m as nat);
    page.to_set_ensures();
    assert(page[0] == MSR_GUEST_OS_ID as nat && page[1] == MSR_HYPERCALL as nat);
    assert(page_msrs().contains(MSR_GUEST_OS_ID as nat));
    assert(page_msrs().contains(MSR_HYPERCALL as nat));
}

/// `lemma_own_regs` for a call that fails: hv-spec's `fast_return` of its status.
proof fn lemma_own_call<B: ControlBlock>(
    s: State,
    t: State,
    cpu: CpuId,
    input: Option<Seq<u8>>,
    m: Report,
    exited: Exited<B>,
    served: Option<CallRegs>,
    read: HostRead,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        exit(s, t, cpu, Exit::FastCall { input }, m),
        child_call(s.vp(s.running(cpu)).regs, input) is Failed,
        exited.answered(served, read),
        reports(exited.info, m),
        child_guest(exited.ran),
        answered_as(s, s.running(cpu), Exit::FastCall { input }, exited, served, read),
    ensures
        ({
            let (v, at, rec) = (s.running(cpu), exited.at(), exited.rec);
            &&& s.vp(v).regs == held(at, at.limits.features) ==> t.vp(v).regs == held(
                rec,
                rec.limits.features,
            )
            &&& s.vp(v).regs == at.view_b(l, pic).regs ==> t.vp(v).regs == rec.view_b(l, pic).regs
        }),
{
    let (r, regs) = (served->Some_0, s.vp(s.running(cpu)).regs);
    lemma_call_regs(exited, r, read, m, l, pic);
    if regs == held(exited.at(), exited.ran.limits.features) || regs == exited.at().view_b(
        l,
        pic,
    ).regs {
        lemma_decoded(exited, r, read, regs, input, l, pic);
    }
}

/// The call that hv decoded from the registers `r` of the VMCALL that `exited` answered and the
/// input that it read, `child::call(model(r), read.input)`, is hv-spec's `child_call` of
/// registers `regs` and the model's input `input`, where `regs` are the ones that the record holds
/// as the exit left it (`Exited::at`), its view's or its stage B model's with APIC side `l` and
/// the PIC's vector `pic`, and hv's call is the model's (`answered_as`'s premise).
proof fn lemma_decoded<B: ControlBlock>(
    exited: Exited<B>,
    r: CallRegs,
    read: HostRead,
    regs: Regs,
    input: Option<Seq<u8>>,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        exited.info.exit is Hypercall,
        exited.answered(Some(r), read),
        read.input == input,
        forall|k: int| 0 <= k < 6 ==> #[trigger] r.xmm[k] == xmm_bits(area(exited.ran), k),
        regs == held(exited.at(), exited.ran.limits.features) || regs == exited.at().view_b(
            l,
            pic,
        ).regs,
    ensures
        child::call(model(r), read.input) == child_call(regs, input),
{
    let at = exited.at();
    reveal(Exited::answered);
    assert(area(at) == area(exited.ran));
    lemma_held_agrees(at, r, l, pic);
    lemma_model(r);
    lemma_call_agrees(r, model(r), regs, input);
    reveal(child_call);
}

/// A VP's run that answered a child's flush, as `exited` says (`child::Exited::answered`), with
/// the call registers `served`, where hv-spec's flush runs from `s` to `u` (`flushed::flush_run`),
/// and the VP's registers at the call (`s`'s) and, in stage B, at the wait's end (`w`'s) are the
/// ones that the record holds as the exit left it (`Exited::at`), its model's with the APIC side
/// `ls` and the PIC's vector `ps` at the call: the record then holds the registers that
/// `FlushDone` gives, its view's in stage A, and its model's in stage B with the APIC side `l` and
/// the PIC's vector `pic` at the wait's end, which `flushed::lemma_flushed_a` and
/// `lemma_flushed_b` take, where the backend reports the flush's end as the call's exit (`n`), as
/// the run states (`child::handled_itself` gives `reports(exited.info, exited.report())`). hv's
/// call is the model's (`answered_as`, `lemma_decoded`). The steps between `t` and `w`, while hv
/// waits for the flush's targets, keep the flush's reps, which `FlushDone` returns, and a stage A
/// VP's registers (`system::keeps_wait`), so in stage A the registers that `s` holds as the
/// record does at the exit do. A stage B VP's receipts may change its registers meanwhile, and a
/// target that runs again leaves the flush's targets.
pub proof fn lemma_flush_regs<B: ControlBlock>(
    s: State,
    t: State,
    steps: Seq<Step>,
    w: State,
    u: State,
    cpu: CpuId,
    input: Option<Seq<u8>>,
    m: Report,
    n: Report,
    exited: Exited<B>,
    served: Option<CallRegs>,
    read: HostRead,
    ls: LocalView,
    ps: Option<u8>,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        flush_run(s, t, steps, w, u, cpu, input, m, n),
        s.running(cpu).partition != ROOT,
        child_call(s.vp(s.running(cpu)).regs, input) is Flush,
        exited.answered(served, read),
        reports(exited.info, n),
        child_guest(exited.ran),
        answered_as(s, s.running(cpu), Exit::FastCall { input }, exited, served, read),
    ensures
        ({
            let (v, at, rec) = (s.running(cpu), exited.at(), exited.rec);
            &&& !s.partitions[v.partition].apic && s.vp(v).regs == held(at, at.limits.features)
                ==> u.vp(v).regs == held(rec, rec.limits.features)
            &&& s.vp(v).regs == at.view_b(ls, ps).regs && w.vp(v).regs == at.view_b(l, pic).regs
                ==> u.vp(v).regs == rec.view_b(l, pic).regs
        }),
{
    let (v, at) = (s.running(cpu), exited.at());
    let (r, regs) = (served->Some_0, s.vp(v).regs);
    lemma_flush_returns(s, t, steps, w, u, cpu, input, m, n);
    lemma_call_regs(exited, r, read, n, l, pic);
    if regs == held(at, at.limits.features) {
        lemma_decoded(exited, r, read, regs, input, l, pic);
    } else if regs == at.view_b(ls, ps).regs {
        lemma_decoded(exited, r, read, regs, input, ls, ps);
    }
}

} // verus!
