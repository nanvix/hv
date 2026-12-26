// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's take-backs of the deliveries that an exit's handling displaces are hv-spec's
//! `Step::Untake` on the VP's model (`Record::view_b`), which `exit::untake` places right before
//! the exit's step. Each lemma takes the step from any state whose VP the model holds, wherever
//! the composition places it.
//! - An NMI or a vLAPIC vector goes back to the APIC side as the VMM's event, in one write of its
//!   history (`apic::untake`, `child::Untaken`). From a state whose VP the model holds with the side
//!   that the hold found (`super::side::models`), the step leaves the VP as the model holds it with
//!   the side that the hold wrote: the vector leaves the ISR (`exit::untaken_regs`, hv-vlapic's
//!   `undispatch`), and the event pends again (`lemma_untake_b`).
//! - The PIC's vector goes back to the run page instead, with no write (`child::Pic::handled`,
//!   `child::PicBack`). The step puts it back only as the VP's only PIC event (`pic_lone`), so from
//!   then on, before hv's run page holds it again, the model's PIC event is the vector that the
//!   entry carried, not the run page's. A vector that the VMM left in the run page makes the drop
//!   no step at all (`lemma_pic_back_b`).
//! - A displaced delivery to redo goes back as the PIC's exactly when the VP's PIC origin, hv's own
//!   register `PENDING_INTERRUPTION_ORIGIN`, is set in its model (`lemma_origin_b`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::access::Apic;
use hv_spec::abi::apic::{apic_of, isr_regs};
use hv_spec::abi::reg_value;
use hv_spec::exit::{untake, untaken_regs};
use hv_spec::prim::{CpuId, ROOT, Regs};
use hv_spec::state::{Event, IrqSource, State, Vp};
use hv_virt::block::ControlBlock;
use hv_vlapic::fixed::spec::undispatch;

use super::side::{lemma_apic_of_b, lemma_vlapic_regs_wf, models};
use crate::apic::history::LocalView;
use crate::apic::plan::spec::tied_view;
use crate::apic::regs::spec::side_regs;
use crate::child::{PicBack, Untaken, spec_is_pic, spec_pic_of};
use crate::record::Record;
use crate::vps::regs::proofs::lemma_origin_pic;
use crate::vps::regs::spec::origin;

verus! {

/// The model's registers with APIC side `l`, whose vLAPIC is side `f`'s once it undoes the
/// dispatch of `vector` (hv-vlapic's `undispatch`), are those with `f`, with the ISR's words that
/// it leaves written over them: the dispatch's undoing changes only the IRR, which the pending
/// events hold rather than the registers, and the ISR.
pub(in crate::switch) proof fn lemma_undispatched(
    regs: Regs,
    f: LocalView,
    l: LocalView,
    vector: u8,
)
    requires
        l.apic == (Apic { ints: undispatch(f.apic.ints, vector), ..f.apic }),
        l.base == f.base,
        l.deadline == f.deadline,
        l.count == f.count,
        l.rate == f.rate,
    ensures
        side_regs(regs, l) == side_regs(regs, f).union_prefer_right(
            isr_regs(f.apic.ints.isr.update(vector as int, false)),
        ),
{
    broadcast use vstd::set_lib::range_set_properties;

    assert(side_regs(regs, l) =~= side_regs(regs, f).union_prefer_right(
        isr_regs(f.apic.ints.isr.update(vector as int, false)),
    ));
}

/// A stage B VP's take-back of a displaced NMI or vLAPIC vector, which its run made as `u` says
/// (`child::Untaken::ok`) from APIC side `f`, the side that the hold found, to side `l`, the one
/// that it wrote, is hv-spec's `Step::Untake` of the VMM's event, in any state `s` whose VP
/// `u.vp`, which CPU `cpu` runs, the model holds with record `rec`, `f` and any PIC vector `pic`
/// (`models`): the step leaves the VP as the model holds it with `l`.
pub proof fn lemma_untake_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    u: Untaken,
    rec: Record<B>,
    pic: Option<u8>,
)
    requires
        u.ok(),
        u.found.value() is Some,
        s.cpus.contains_key(cpu),
        s.running(cpu) == u.vp,
        u.vp.partition != ROOT,
        s.partitions[u.vp.partition].apic,
        models(s.vp(u.vp), rec, u.found.value()->Some_0, pic),
    ensures
        ({
            let x = s.vp(u.vp);
            let post = s.with_vp(
                u.vp,
                Vp { regs: untaken_regs(true, x, u.event), events: x.events.insert(u.event), ..x },
            );
            &&& untake(s, post, cpu, u.event)
            &&& models(post.vp(u.vp), rec, u.left.value()->Some_0, pic)
        }),
{
    let (x, e) = (s.vp(u.vp), u.event);
    let (f, l) = (u.found.value()->Some_0, u.left.value()->Some_0);
    let regs = rec.view(x.events).regs;
    lemma_vlapic_regs_wf(f);
    lemma_apic_of_b(rec, f, pic);
    assert(apic_of(x) == f.apic);
    let y = Vp { regs: untaken_regs(true, x, e), events: x.events.insert(e), ..x };
    let m = rec.view_b(l, pic);
    assert(x.regs == side_regs(regs, f));
    if e.vector != 2 && e.vector < 256 {
        lemma_undispatched(regs, f, l, e.vector as u8);
    }
    assert(m.regs == side_regs(regs, l));
    assert(y.regs == m.regs);
    assert(y.events =~= m.events);
}

/// hv's handling of the PIC's vector that a stage B VP's entry carried, which an exit's handling
/// displaced (`child::Pic::handled`, as `p` says, `child::PicBack::ok`), in any state `s` whose
/// VP, which CPU `cpu` runs, the model holds with record `rec`, tied APIC side `l` and the run
/// page's vector (`models`). If the run page holds none, or the same vector, hv-spec's
/// `Step::Untake` of the PIC's event puts it back as the VP's only PIC event (`pic_lone`), and the
/// model holds the VP with the vector that the entry carried as its PIC event, which hv's run page
/// holds again once the handling ends. If the VMM left another vector there, hv-spec has no such
/// step, and the run page keeps the VMM's vector: the displaced one is lost.
pub proof fn lemma_pic_back_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    p: PicBack,
    rec: Record<B>,
    l: LocalView,
)
    requires
        p.ok(),
        p.displaced(),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        tied_view(l),
        models(s.vp(s.running(cpu)), rec, l, p.left),
    ensures
        ({
            let v = s.running(cpu);
            let x = s.vp(v);
            let e = Event { source: IrqSource::Pic, vector: p.carried->Some_0 as nat };
            let post = s.with_vp(v, Vp { events: x.events.insert(e), ..x });
            if p.left is None || p.left == p.carried {
                &&& untake(s, post, cpu, e)
                &&& models(post.vp(v), rec, l, p.carried)
                &&& p.back == p.carried
            } else {
                &&& forall|t: State| !#[trigger] untake(s, t, cpu, e)
                &&& p.back == p.left
            }
        }),
{
    reveal(spec_is_pic);
    let x = s.vp(s.running(cpu));
    let c = p.carried->Some_0;
    let e = Event { source: IrqSource::Pic, vector: c as nat };
    if let Some(w) = p.left {
        if w != c {
            assert(x.events.insert(e).contains(Event { source: IrqSource::Pic, vector: w as nat }));
            return;
        }
    }
    assert(x.events.insert(e) =~= rec.view_b(l, p.carried).events);
}

/// A stage B VP's delivery to redo, which an exit's handling may displace, goes back as the PIC's,
/// to the run page (`child::Pic::handled`), rather than to the APIC side (`child::give_back`),
/// exactly when the VP's PIC origin, hv's own register `PENDING_INTERRUPTION_ORIGIN`, is set in its
/// model with any APIC side `l` and PIC vector `pic`: the run carries the delivery's vector as the
/// PIC's from the record's mark (`child::spec_pic_of`, which `child::run` keeps before each
/// plan), and the origin reads the same mark (`vps::regs::spec::origin`).
pub proof fn lemma_origin_b<B: ControlBlock>(
    rec: Record<B>,
    carried: Option<u8>,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        rec.apic,
        carried == spec_pic_of(rec.redo, rec.redo_pic),
    ensures
        spec_is_pic(rec.redo, carried) <==> reg_value(
            rec.view_b(l, pic).regs,
            name::PENDING_INTERRUPTION_ORIGIN.0 as nat,
        ) == 1,
{
    broadcast use vstd::set_lib::range_set_properties;

    reveal(spec_is_pic);
    reveal(spec_pic_of);
    lemma_origin_pic(rec);
    let o = name::PENDING_INTERRUPTION_ORIGIN.0 as nat;
    let regs = rec.view_b(l, pic).regs;
    assert(regs.contains_key(o) && regs[o] == origin(rec));
}

} // verus!
