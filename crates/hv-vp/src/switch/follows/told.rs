// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The grounds on which hv forwards a child's exit, or serves it itself (`switch::forwarded::grounds`,
//! `switch::serving::grounds`), from what the host answered at the exit, which the run logs
//! (`child::steps::told`, #3292).
//!
//! At an exit that hv asks the host about, the run's step is one that the answers route there
//! (`Asked::route`), and they're of the VP's guest (`Asked::of`): while hv keeps the page, the TLFS
//! refuses its VMCALL exactly when `refuses` says, and a call that hv asks the hypercall policy about
//! has the call code that `code` says. Where the answers are the VP's partition's, on the word of hv's
//! DispatchVp glue (`spec::answered_by`), hv-spec's state has the grounds: the registers that the VP ran
//! to, which the record holds (`spec::Leg::regs`), give hv-spec's `refused` and `child_code` from the
//! guest as hv reads them (`lemma_refused_regs`, `lemma_code_regs`).

use vstd::arithmetic::power2::{lemma_pow2_adds, lemma2_to64, lemma2_to64_rest, pow2};
use vstd::prelude::*;

use hv_abi_verus::policy::{HYPERCALL_PAGE_MSRS, MSR_GUEST_OS_ID, MSR_HYPERCALL};
use hv_abi_verus::register::register_name as name;
use hv_partition::ports::vps::TSC;
use hv_spec::abi::child::{call_code, control};
use hv_spec::abi::decode::vp::known_register;
use hv_spec::abi::{long_mode, reg, reg_value};
use hv_spec::exit::{keeps_page, refused};
use hv_spec::hypercall::fast_path::page_msrs;
use hv_spec::hypercall::{child_code, cpl};
use hv_spec::state::{HypercallPage, Partition};
use hv_virt::block::ControlBlock;
use hv_virt::exit::{Disposition, Exit as HvExit};
use hv_virt::guest::{Owned, Reg, Segment};

use super::spec::{Leg, answered_by, at, runs_child};
use crate::child::call::CallRegs;
use crate::child::call::proofs::lemma_model;
use crate::child::call::spec::{model, of_guest};
use crate::child::spec::vmcall_refused;
use crate::child::steps::{Asked, Phase, Step, told};
use crate::child::{Exited, Served, Stop};
use crate::record::Record;
use crate::record::spec::child_guest;
use crate::root::spec::long_mode as runs_64_bit;
use crate::switch::answered::{lemma_efer_view, lemma_held_view};
use crate::switch::forwarded::grounds;
use crate::switch::serving;
use crate::switch::stage_b::hlt::lemma_long_mode_held;
use crate::vps::regs::Loc;
use crate::vps::regs::spec::{at as placed_value, held, loc, segment_bits};

verus! {

/// hv keeps partition `part`'s hypercall page exactly when its MSR policy covers the guest OS ID MSR
/// and the hypercall MSR.
proof fn lemma_keeps_page(part: Partition)
    ensures
        keeps_page(part) == (part.policy.msrs.contains(MSR_GUEST_OS_ID as nat)
            && part.policy.msrs.contains(MSR_HYPERCALL as nat)),
{
    let page = HYPERCALL_PAGE_MSRS@.map_values(|m: u32| m as nat);
    page.to_set_ensures();
    assert(page.len() == 2 && page[0] == MSR_GUEST_OS_ID as nat && page[1] == MSR_HYPERCALL as nat);
    assert(page_msrs() == page.to_set());
}

/// The registers that the VP has once it ran to record `rec`'s (`Leg::regs`) hold `rec`'s register
/// `n`, below 80000H, and run in 64-bit mode where its guest does.
proof fn lemma_regs<B: ControlBlock>(leg: Leg<B>, rec: Record<B>, n: nat)
    requires
        known_register(n),
        n != TSC,
        n < 0x8_0000,
    ensures
        reg_value(leg.regs(rec), n) == placed_value(rec, loc(n)),
        long_mode(leg.regs(rec)) == runs_64_bit(rec.block.guest()),
{
    let regs = held(rec, rec.limits.features);
    lemma_long_mode_held(rec);
    match leg.side {
        Some(l) => {
            assert(leg.regs(rec) == rec.view_b(l, None).regs);
            lemma_held_view(rec, l, None, n);
            lemma_held_view(rec, l, None, reg(name::CS));
            lemma_efer_view(regs, l);
        },
        None => lemma_held_view(rec, arbitrary(), None, n),
    }
}

/// CR0.PE as a child reads it, through its shadow, is its own, where hv owns no PE.
proof fn lemma_pe(cr0: u64, owned: Owned)
    requires
        owned.mask & 1 == 0,
    ensures
        (owned.visible(cr0) as nat % 2 == 0) == (cr0 & 1 == 0),
{
    let (v, mask, shadow) = (owned.visible(cr0), owned.mask, owned.shadow);
    assert(v == (cr0 & !mask) | (shadow & mask));
    assert((v % 2 == 0) == (cr0 & 1 == 0)) by (bit_vector)
        requires
            v == (cr0 & !mask) | (shadow & mask),
            mask & 1 == 0,
    ;
}

/// The DPL in bits 6:5 of a segment's attributes is bits 118:117 of its TLFS value, where its
/// fields fit.
proof fn lemma_dpl(base: u64, limit: u64, selector: u64, attributes: u64)
    requires
        limit <= 0xffff_ffff,
        selector <= 0xffff,
        attributes <= 0xffff,
    ensures
        (segment_bits(base, limit, selector, attributes) as nat / pow2(117)) % 4 == ((attributes
            >> 5u64) & 3) as nat,
{
    let v = segment_bits(base, limit, selector, attributes);
    lemma2_to64();
    lemma2_to64_rest();
    lemma_pow2_adds(64, 53);
    assert(pow2(64) * pow2(53) == 0x20_0000_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
        requires
            pow2(64) == 0x1_0000_0000_0000_0000,
            pow2(53) == 0x20_0000_0000_0000,
    ;
    assert((v / 0x20_0000_0000_0000_0000_0000_0000_0000u128) % 4 == ((attributes >> 5u64)
        & 3) as u128) by (bit_vector)
        requires
            v == (base as u128) | ((limit as u128) << 64u128) | ((selector as u128) << 96u128) | ((
            attributes as u128) << 112u128),
            limit <= 0xffff_ffff,
            selector <= 0xffff,
            attributes <= 0xffff,
    ;
}

/// The TLFS refuses a VMCALL from the registers that the VP has once it ran to record `rec`'s, of a
/// partition whose hypercall page is `page`, exactly where hv refuses its guest's (`vmcall_refused`),
/// whose CR0.PE hv doesn't own (`child_guest`).
proof fn lemma_refused_regs<B: ControlBlock>(leg: Leg<B>, rec: Record<B>, page: HypercallPage)
    requires
        child_guest(rec),
    ensures
        refused(leg.regs(rec), page) == vmcall_refused(rec.block.guest(), page.msr as u64),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (g, ss) = (rec.block.guest(), Segment::Ss);
    reveal(cpl);
    lemma2_to64();
    lemma_regs(leg, rec, reg(name::CR0));
    assert(loc(reg(name::CR0)) == Loc::Cr0);
    lemma_regs(leg, rec, reg(name::SS));
    assert(loc(reg(name::SS)) == Loc::Segment(ss));
    rec.block.lemma_regs_fit();
    assert(Reg::Limit(ss).fits(g.reg(Reg::Limit(ss))));
    assert(Reg::Selector(ss).fits(g.reg(Reg::Selector(ss))));
    assert(Reg::Attributes(ss).fits(g.reg(Reg::Attributes(ss))));
    lemma_dpl(
        g.reg(Reg::Base(ss)),
        g.reg(Reg::Limit(ss)),
        g.reg(Reg::Selector(ss)),
        g.reg(Reg::Attributes(ss)),
    );
    lemma_pe(g.reg(Reg::Cr0), g.cr0_owned);
}

/// A child's VMCALL from the registers that the VP has once it ran to record `rec`'s has the call
/// code of `r`, the call's registers from its guest (`of_guest`).
proof fn lemma_code_regs<B: ControlBlock>(leg: Leg<B>, rec: Record<B>, r: CallRegs)
    requires
        r == of_guest(rec.block.guest(), r.xmm),
    ensures
        child_code(leg.regs(rec)) == call_code(model(r)),
{
    reveal(child_code);
    lemma_model(r);
    lemma_regs(leg, rec, reg(name::RAX));
    lemma_regs(leg, rec, reg(name::RCX));
    lemma_regs(leg, rec, reg(name::RDX));
    assert(control(leg.regs(rec)) == control(model(r)));
}

/// The host's answers `a` at the exit where the leg's step starts sent it to `d` (`told`), and the
/// state where the VP ran to record `rec`, whose block is the one there, has them as the VP's
/// partition's: hv keeps its hypercall page as `a` says, and the TLFS refuses the VMCALL, or it has the
/// call code, that `a` says.
proof fn lemma_answers<B: ControlBlock>(leg: Leg<B>, rec: Record<B>, d: Disposition) -> (a: Asked)
    requires
        leg.starts(),
        leg.given(),
        told(leg.from, d),
        rec.block == leg.from.rec.block,
    ensures
        leg.from.phase matches Phase::Exited { info, did, .. } && {
            &&& did.asked == Some(a)
            &&& a.exit == info.exit && a.apic == leg.from.rec.apic
            &&& a.route(did.vmms) == d
        },
        ({
            let (s, v) = (leg.ran(rec), leg.ran(rec).running(leg.cpu));
            let (part, regs) = (s.partitions[v.partition], s.vp(v).regs);
            &&& v == leg.v
            &&& answered_by(part, a)
            &&& a.exit is Hypercall ==> keeps_page(part) == a.keeps()
            &&& a.exit is Hypercall && a.keeps() ==> a.refuses == refused(regs, part.hypercall_page)
            &&& a.listing() ==> a.code as nat == child_code(regs)
        }),
{
    reveal(at);
    reveal(Leg::given);
    let a = leg.from.phase->Exited_did.asked->Some_0;
    let (s, v) = (leg.ran(rec), leg.v);
    let part = s.partitions[v.partition];
    assert(part == Partition { vps: part.vps, ..leg.s.partitions[v.partition] });
    lemma_keeps_page(part);
    if a.exit is Hypercall && a.keeps() {
        lemma_refused_regs(leg, rec, part.hypercall_page);
    }
    if a.listing() {
        lemma_code_regs(leg, rec, a.control);
    }
    a
}

/// hv-spec's state where the VP ran to an exit that hv forwards has the grounds for it: by the host's
/// answers, which the run logs, for an MSR and a VMCALL, and by `Leg::given` for a nested fault
/// (`Host::spurious`).
pub proof fn lemma_forwarded_grounds<B: ControlBlock>(leg: Leg<B>, e: Exited<B>, stop: Stop)
    requires
        leg.starts(),
        leg.given(),
        leg.step == Step::Forwarded(e, stop),
    ensures
        grounds(leg.ran(e.at()), leg.cpu, e.info.exit),
{
    if e.info.exit is NestedFault {
        reveal(Leg::given);
    } else if e.info.exit is Msr || e.info.exit is Hypercall {
        lemma_answers(leg, e.at(), Disposition::ToRoot);
    }
}

/// hv-spec's state where the VP ran to an exit that hv serves itself, `x`, has the grounds for it: by
/// the host's answers, which the run logs, and what hv read of the host to answer it, which is the
/// model's (`serving::values`).
pub proof fn lemma_serving_grounds<B: ControlBlock>(leg: Leg<B>, x: Served<B>)
    requires
        leg.starts(),
        leg.given(),
        leg.step == Step::Served(x),
    ensures
        serving::grounds(leg.ran(x.exited.at()), leg.cpu, x),
{
    let s = leg.ran(x.exited.at());
    assert(serving::values(s, leg.cpu, x)) by {
        reveal(Leg::given);
    }
    match x.exited.info.exit {
        HvExit::Msr { .. } => {
            let a = lemma_answers(leg, x.exited.at(), Disposition::Handle);
            assert(a.asks_msr() && a.covered);
        },
        HvExit::Hypercall => {
            let a = lemma_answers(leg, x.exited.at(), Disposition::Handle);
            assert(a.keeps() && (a.refused() || a.served()));
            assert(a.served() == (x.calls is Some));
        },
        _ => {},
    }
}

} // verus!
