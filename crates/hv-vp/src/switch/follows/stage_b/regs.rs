// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers of a stage B VP once hv did its work at an exit (`spec::worked`): hv-spec's VP has
//! those of each record that the exit's end leaves (`spec::ended`), as `spec::at` asks, and as the
//! run's end has them where the work ended the run (`spec::Leg::end`). After an access to an x2APIC
//! MSR, by CR8, or at the xAPIC page, they're the ones that `switch::synthetic`,
//! `switch::cr_exit` and `switch::stage_b::page` have hv-spec's `Exit::Apic` leave
//! (`lemma_access_ended`); after a HLT, that record is the one that the exit left
//! (`lemma_ended_kept`).

use vstd::prelude::*;

use hv_hwspec::insn::mov::Mov;
use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::timer::Count;
use hv_spec::abi::apic::{vlapic_names, with_vlapic_regs, written_regs};
use hv_spec::exit::{
    ApicAccess, cr8_read, cr8_written, msr_read, msr_refused, msr_written, page_loaded, page_stored,
};
use hv_spec::prim::Regs;
use hv_spec::state::State;
use hv_virt::block::ControlBlock;

use super::super::side::lemma_held_over;
use super::super::spec::{Leg, ended, holds, kept};
use super::work::{apic_end, lemma_runs};
use crate::apic::access::Outcome;
use crate::apic::access::spec::applies;
use crate::child::spec::{code_mode, gpr_answered, msr_answered, vlapic_access};
use crate::child::steps::{Phase, Point, Step};
use crate::child::{Accessed, concluded};
use crate::record::Record;
use crate::root::hvctl::proofs::lemma_gprs;
use crate::switch::cr_exit::lemma_cr8_answered;
use crate::switch::exited::lemma_held_saved;
use crate::switch::stage_b::access::lemma_cr8_named;
use crate::switch::stage_b::page::{lemma_page_loaded, lemma_page_stored};
use crate::switch::synthetic::{lemma_msr_read, lemma_msr_refused, lemma_msr_written};

verus! {

/// A write of the vLAPIC's registers leaves the others as they were.
proof fn lemma_outside(regs: Regs, a: Apic, base: u64, deadline: u64, c: Count)
    ensures
        written_regs(regs, a, base, deadline, c).remove_keys(vlapic_names()) == regs.remove_keys(
            vlapic_names(),
        ),
{
    broadcast use vstd::set_lib::range_set_properties;

    let n = vlapic_names();
    assert(written_regs(regs, a, base, deadline, c).remove_keys(n) =~= regs.remove_keys(n));
}

/// Taking the vLAPIC's registers from `before` leaves the others of `regs` as they were.
proof fn lemma_with(regs: Regs, before: Regs)
    ensures
        with_vlapic_regs(regs, before).remove_keys(vlapic_names()) == regs.remove_keys(
            vlapic_names(),
        ),
{
    let n = vlapic_names();
    assert(with_vlapic_regs(regs, before).remove_keys(n) =~= regs.remove_keys(n));
}

/// Where hv's work at the exit of point `p` raised nothing, the record that the exit's end leaves is
/// the one that the exit left (`kept`).
pub(super) proof fn lemma_ended_kept<B: ControlBlock>(p: Point<B>, rec: Record<B>)
    requires
        p.phase matches Phase::Exited { did, .. } && did.own is Done,
        ended(p, rec),
    ensures
        rec == kept(p),
{
    reveal(concluded);
}

/// A MOV to CR8 reads no value: the vLAPIC writes or refuses it (`exit::apic_allows`).
proof fn lemma_cr8_write_reads<B: ControlBlock>(a: Accessed<B>)
    requires
        a.ok(),
    ensures
        a.access is Cr8Write ==> !(a.outcome is Read),
{
    reveal(applies);
}

/// An access to the xAPIC page that the vLAPIC served, from the side that the hold found, is the
/// MOV of `a.len` bytes that `child::spec::page_op` says: a load reads a value below 2^32 into one
/// of the 16 general registers, `a.gpr`, and a store writes (`exit::apic_allows`).
proof fn lemma_page_served<B: ControlBlock>(a: Accessed<B>)
    requires
        a.ok(),
        a.access is PageRead || a.access is PageWrite,
        a.found.value() is Some,
        !(a.outcome is Unclaimed),
    ensures
        a.op matches ApicAccess::Page { mov, len, .. } && len == a.len as nat && {
            &&& a.access is PageRead ==> {
                &&& a.outcome matches Outcome::Read(value) && value <= 0xffff_ffff
                &&& mov matches Mov::Load { dst, .. } && dst.index == a.gpr
                &&& a.gpr < 16
            }
            &&& a.access is PageWrite ==> a.outcome is Written
        },
{
    reveal(applies);
    let p = a.op;
    lemma_gprs(code_mode(a.rec.block.guest()), p->Page_insn, p->Page_mov, p->Page_len);
}

/// After access `a` to the vLAPIC, which hv completed or which faults, hv-spec's VP in `t`, where
/// its `Exit::Apic` led (`work::apic_end`), has the registers of record `rec`, which the exit's end
/// leaves: `msr_read`, `msr_written`, `cr8_read`, `cr8_written`, `msr_refused`, `page_loaded` or
/// `page_stored` of the ones that the VP ran to, from the record that the exit left (`kept`), as
/// `switch::synthetic`, `switch::cr_exit` and `switch::stage_b::page` have them, but for the
/// vLAPIC's. An EOI that the vLAPIC broadcasts ends the run there, and the idle VP has them too.
pub(super) proof fn lemma_access_ended<B: ControlBlock>(
    leg: Leg<B>,
    a: Accessed<B>,
    t: State,
    rec: Record<B>,
)
    requires
        leg.step == Step::Accessed(a),
        leg.starts(),
        leg.given(),
        leg.from.rec.apic,
        !(a.outcome is Unclaimed),
        t == apic_end(a, a.left.value()->Some_0, leg.ran(kept(leg.from)), leg.cpu),
        ended(leg.to, rec),
    ensures
        holds(t, leg.v, rec),
{
    let (k, l, m) = (kept(leg.from), a.left.value()->Some_0, a.rec.block.exit_report());
    let (b, f, pic, v) = (leg.ran(k), leg.side->Some_0, leg.from.left, leg.v);
    let cr8 = a.access is Cr8Read || a.access is Cr8Write;
    let page = a.access is PageRead || a.access is PageWrite;
    lemma_runs(leg, k);
    lemma_held_saved(k, a.info, leg.from.phase->held, m);
    reveal(concluded);
    reveal(vlapic_access);
    assert(a.found.value() == leg.side) by {
        reveal(Leg::given);
    }
    if cr8 {
        lemma_cr8_named(a);
    }
    if page {
        lemma_page_served(a);
    }
    let regs = b.vp(v).regs;
    let done = match a.outcome {
        Outcome::Read(value) => if page {
            let mov = a.op->Page_mov;
            let mid = choose|mid: B| #[trigger]
                gpr_answered(a.rec.block, mid, leg.to.rec.block, a.gpr, value, a.len);
            lemma_page_loaded(k, Record { block: mid, ..k }, rec, mov, a.gpr, value, a.len, f, pic);
            page_loaded(regs, mov, a.len as nat, value as nat)
        } else if cr8 {
            lemma_cr8_write_reads(a);
            let mid = choose|mid: B| #[trigger]
                gpr_answered(a.rec.block, mid, leg.to.rec.block, a.gpr, value, a.len);
            lemma_cr8_answered(k, Record { block: mid, ..k }, rec, a.gpr, value, a.len, m, f, pic);
            cr8_read(regs, value as nat, m)
        } else {
            let mid = choose|mid: B| #[trigger]
                msr_answered(a.rec.block, mid, leg.to.rec.block, value, a.len);
            lemma_msr_read(k, Record { block: mid, ..k }, rec, value, a.len, m, f, pic);
            msr_read(regs, value as nat, m)
        },
        Outcome::Written(_) => if page {
            lemma_page_stored(k, rec, a.len, f, pic);
            page_stored(regs, a.len as nat)
        } else {
            lemma_msr_written(k, rec, a.len, m, f, pic);
            if cr8 {
                reveal(msr_written);
                reveal(cr8_written);
                cr8_written(regs, m)
            } else {
                msr_written(regs, m)
            }
        },
        _ => {
            lemma_msr_refused(k, rec, m, f, pic);
            msr_refused(regs, m)
        },
    };
    lemma_with(done, regs);
    lemma_outside(with_vlapic_regs(done, regs), l.apic, l.base, l.deadline, l.count);
    lemma_held_over(rec, f);
    let n = vlapic_names();
    assert(t.vp(v).regs.remove_keys(n) == done.remove_keys(n));
    assert(done == rec.view_b(f, pic).regs);
}

} // verus!
