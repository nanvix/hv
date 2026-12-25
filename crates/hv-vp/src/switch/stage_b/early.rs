// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's run that ends before its entry, because hvdrv's timer would miss the vLAPIC's
//! deadline (`apic::timer::rearms`), is hv-spec's `Exit::Yield` right after the plan hold's last
//! write: the injection of what the plan took fresh (`super::inject`), or the stutter of a plan
//! that took nothing (`lemma_early_b`). hv returns the CPU to the root on its own, before any entry,
//! and the model's yield keeps the VP's registers as the injection left them, with the event that
//! it took waiting there as the delivery to redo (hv-spec's `exit::injected`), and the side that
//! the hold wrote as the VP's vLAPIC, pending events and activity (`super::side::models_apic`).
//! hv's record holds the same delivery to redo, the plan's injection, and the run page the PIC's
//! vector that the plan left (`child::Late`), so the record and the run page that the run returns
//! hold the VP as the yield leaves it (`lemma_late_b`, T7). An entry that ran nothing, refused or
//! gated, leaves the VP the same way: it changes only the block's plan and TSC offset
//! (`child::replanned`), which the VP's model doesn't read (`lemma_replanned_view`), and gives the
//! plan's injection back to requeue. Where hv's checks refused it, the return is hv-spec's
//! `Exit::EntryRefused` instead (`crate::switch::refused`). An exit's handling takes the PIC's vector
//! that the record's delivery to redo carries once the plan's injection is in (`lemma_late_carries`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::pending;
use hv_spec::abi::apic::vlapic_names;
use hv_spec::exit::{Exit, ExitInfo, exit, inject, injected, to_root};
use hv_spec::prim::{CpuId, ROOT, Regs};
use hv_spec::state::{Event, RunState, State, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::event::spec::{after_inject, delivers};

use super::inject::{lemma_inject_b, lemma_queued};
use super::lemma_apart;
use super::side::{models, models_apic};
use crate::apic::history::LocalView;
use crate::apic::plan::spec::fresh;
use crate::apic::regs::spec::side_regs;
use crate::child::{Late, PlannedB, replanned, spec_pic_of};
use crate::record::Record;
use crate::vps::regs::proofs::lemma_origin_pic;
use crate::vps::regs::spec::held;

verus! {

/// A stage B VP's run that ends before the entry that `planned` planned (`child::PlannedB::ok`),
/// from a state `s` whose VP on CPU `cpu` the model holds with the APIC side that the plan read
/// (`models`), is hv-spec's `Exit::Yield`, with any report `info`, right after the plan hold's
/// write: the injection of the event `e` that the plan took fresh (`lemma_inject_b`), or nothing
/// for a stutter. The yield leaves the VP idle, with the registers that the injection left, and
/// with the side that the hold wrote as its vLAPIC, pending events and activity (`models_apic`),
/// with no PIC vector left if the plan took the PIC's.
pub proof fn lemma_early_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    planned: PlannedB<B>,
    info: ExitInfo,
) -> (e: Event)
    requires
        planned.ok(),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        s.partitions[s.running(cpu).partition].apic,
        models(s.vp(s.running(cpu)), planned.rec, planned.before, planned.pic),
    ensures
        ({
            let v = s.running(cpu);
            let left = if planned.from {
                None
            } else {
                planned.pic
            };
            let t = if fresh(planned.redo, planned.plan.inject) is Some {
                after_inject(s, cpu, e)
            } else {
                s
            };
            &&& fresh(planned.redo, planned.plan.inject) is Some ==> inject(s, t, cpu, e)
            &&& exit(t, to_root(t, cpu, Exit::Yield, info), cpu, Exit::Yield, info)
            &&& to_root(t, cpu, Exit::Yield, info).vp(v) == (Vp {
                run: RunState::Idle,
                window: false,
                ..t.vp(v)
            })
            &&& models_apic(
                to_root(t, cpu, Exit::Yield, info).vp(v),
                planned.rec,
                planned.after,
                left,
            )
        }),
{
    let e = lemma_inject_b(s, cpu, planned);
    let v = s.running(cpu);
    let t = if fresh(planned.redo, planned.plan.inject) is Some {
        after_inject(s, cpu, e)
    } else {
        s
    };
    assert(t.cpus == s.cpus && t.running(cpu) == v);
    let u = to_root(t, cpu, Exit::Yield, info);
    assert(u.vp(v) == (Vp { run: RunState::Idle, window: false, ..t.vp(v) }));
    e
}

/// Registers that agree on the vLAPIC's names and outside them are the same.
pub(in crate::switch) proof fn lemma_split(a: Regs, b: Regs)
    requires
        a.restrict(vlapic_names()) == b.restrict(vlapic_names()),
        a.remove_keys(vlapic_names()) == b.remove_keys(vlapic_names()),
    ensures
        a == b,
{
    let n = vlapic_names();
    assert forall|k: nat| #[trigger] a.contains_key(k) == b.contains_key(k) by {
        if n.contains(k) {
            assert(a.restrict(n).contains_key(k) == b.restrict(n).contains_key(k));
        } else {
            assert(a.remove_keys(n).contains_key(k) == b.remove_keys(n).contains_key(k));
        }
    }
    assert forall|k: nat| #[trigger] a.contains_key(k) implies a[k] == b[k] by {
        if n.contains(k) {
            assert(a.restrict(n)[k] == b.restrict(n)[k]);
        } else {
            assert(a.remove_keys(n)[k] == b.remove_keys(n)[k]);
        }
    }
    assert(a =~= b);
}

/// hv-spec's `exit::injected` writes the pending interruption and its PIC origin, which are none
/// of the vLAPIC's names: it keeps the vLAPIC's registers of `regs`, and writes the others as it
/// does for any registers `other` that agree with `regs` outside the vLAPIC's names.
proof fn lemma_injected_apart(regs: Regs, other: Regs, e: Event)
    requires
        regs.remove_keys(vlapic_names()) == other.remove_keys(vlapic_names()),
    ensures
        injected(regs, e).restrict(vlapic_names()) == regs.restrict(vlapic_names()),
        injected(regs, e).remove_keys(vlapic_names()) == injected(other, e).remove_keys(
            vlapic_names(),
        ),
{
    broadcast use vstd::set_lib::range_set_properties;

    reveal(injected);
    let n = vlapic_names();
    let (pi, origin) = (
        name::PENDING_INTERRUPTION.0 as nat,
        name::PENDING_INTERRUPTION_ORIGIN.0 as nat,
    );
    lemma_apart(pi);
    assert(!n.contains(origin));
    assert(regs.remove_keys(n).contains_key(origin) == other.remove_keys(n).contains_key(origin));
    assert(injected(regs, e).restrict(n) =~= regs.restrict(n));
    let (a, b) = (injected(regs, e).remove_keys(n), injected(other, e).remove_keys(n));
    assert forall|k: nat| #[trigger] a.contains_key(k) == b.contains_key(k) by {
        if k != pi && k != origin && !n.contains(k) {
            assert(regs.remove_keys(n).contains_key(k) == other.remove_keys(n).contains_key(k));
        }
    }
    assert forall|k: nat| #[trigger] a.contains_key(k) implies a[k] == b[k] by {
        if k != pi && k != origin {
            assert(regs.remove_keys(n)[k] == other.remove_keys(n)[k]);
        }
    }
    assert(a =~= b);
}

/// The model of a stage B VP with APIC side `l` holds registers `regs` with the side's in place of
/// the vLAPIC's names (`apic::regs::spec::side_regs`): outside those names it holds `regs`, and
/// on them it holds the same for any registers `other` that agree with `regs` there.
proof fn lemma_side_apart(regs: Regs, other: Regs, l: LocalView)
    requires
        regs.restrict(vlapic_names()) == other.restrict(vlapic_names()),
    ensures
        side_regs(regs, l).restrict(vlapic_names()) == side_regs(other, l).restrict(vlapic_names()),
        side_regs(regs, l).remove_keys(vlapic_names()) == regs.remove_keys(vlapic_names()),
{
    broadcast use vstd::set_lib::range_set_properties;

    let n = vlapic_names();
    assert forall|k: nat| n.contains(k) implies #[trigger] regs.contains_key(k)
        == other.contains_key(k) && (regs.contains_key(k) ==> regs[k] == other[k]) by {
        assert(regs.restrict(n).contains_key(k) == other.restrict(n).contains_key(k));
        if regs.contains_key(k) {
            assert(regs.restrict(n)[k] == other.restrict(n)[k]);
        }
    }
    assert(side_regs(regs, l).restrict(n) =~= side_regs(other, l).restrict(n));
    assert(side_regs(regs, l).remove_keys(n) =~= regs.remove_keys(n));
}

/// Records that differ only in a control block whose guest took another plan and TSC offset
/// (`child::replanned`), as an entry that ran nothing leaves it, hold the same stage B VP: the VP's
/// model reads none of those.
pub(in crate::switch) proof fn lemma_replanned_view<B: ControlBlock>(
    a: Record<B>,
    b: Record<B>,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        b == (Record { block: b.block, ..a }),
        replanned(a.block.guest(), b.block.guest()),
    ensures
        b.view_b(l, pic) == a.view_b(l, pic),
{
    reveal(replanned);
    assert(held(b, a.limits.features) =~= held(a, a.limits.features));
}

/// The PIC's vector that a stage B VP's entry carries (`child::Late::carries`) is the one that the
/// plan left for the run (`child::PlannedB::moved`): the run page's vector, if the plan injects it
/// fresh, and otherwise the PIC's vector of the record's delivery to redo, which the plan injects
/// again, if it injects anything (hv-virt's `chosen`).
pub proof fn lemma_late_carries<B: ControlBlock>(late: Late<B>)
    requires
        late.ok(),
    ensures
        late.carries() == late.planned.moved(late.planned.pic, late.carried).1,
{
    reveal(Late::ok);
    reveal(PlannedB::moved);
    reveal(spec_pic_of);
}

/// A stage B VP's run that ends before the entry that it planned ran anything, as `late` says
/// (`child::Late::ok`), from a state `s` whose VP on CPU `cpu` the model holds with the APIC side
/// that the plan read (`models`), is hv-spec's `Exit::Yield`, with any report `info`, right after
/// the plan hold's write (`lemma_early_b`), and the record and run page that the run leaves hold
/// the VP as the yield leaves it (`Record::view_b`): the plan's fresh injection of event `e`, if
/// any, waits as the delivery to redo, as hv-spec's `exit::injected` queues it, marked the PIC's
/// exactly for the PIC's event (`lemma_queued`), and a stutter leaves the record's delivery as it
/// was.
pub proof fn lemma_late_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    late: Late<B>,
    info: ExitInfo,
) -> (e: Event)
    requires
        late.ok(),
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        s.partitions[s.running(cpu).partition].apic,
        models(s.vp(s.running(cpu)), late.planned.rec, late.planned.before, late.planned.pic),
    ensures
        ({
            let (v, p) = (s.running(cpu), late.planned);
            let t = if fresh(p.redo, p.plan.inject) is Some {
                after_inject(s, cpu, e)
            } else {
                s
            };
            &&& fresh(p.redo, p.plan.inject) matches Some(i) ==> {
                &&& inject(s, t, cpu, e)
                &&& delivers(i, e)
                &&& (e.source is Pic) == p.from
            }
            &&& exit(t, to_root(t, cpu, Exit::Yield, info), cpu, Exit::Yield, info)
            &&& to_root(t, cpu, Exit::Yield, info).vp(v) == late.rec.view_b(p.after, late.left)
        }),
{
    reveal(Late::ok);
    let p = late.planned;
    let (v, rec, f) = (s.running(cpu), p.rec, p.rec.limits.features);
    let e = lemma_inject_b(s, cpu, p);
    let t = if fresh(p.redo, p.plan.inject) is Some {
        after_inject(s, cpu, e)
    } else {
        s
    };
    assert(t.cpus == s.cpus && t.running(cpu) == v);
    let u = to_root(t, cpu, Exit::Yield, info);
    assert(u.vp(v) == (Vp { run: RunState::Idle, window: false, ..t.vp(v) }));
    // The record as the plan left it, before an entry that ran nothing took its block.
    let planned = Record { block: rec.block, ..late.rec };
    lemma_replanned_view(planned, late.rec, p.after, late.left);
    let y = planned.view_b(p.after, late.left);
    reveal(spec_pic_of);
    reveal(PlannedB::moved);
    lemma_origin_pic(rec);
    lemma_origin_pic(planned);
    match fresh(p.redo, p.plan.inject) {
        None => {
            assert(planned.redo == rec.redo);
            assert(held(planned, f) =~= held(rec, f));
            assert(u.vp(v) == y);
        },
        Some(i) => {
            if let Injection::Interrupt { vector } = i {
                if !p.from {
                    assert(pending(p.before.apic.ints) == Some(vector));
                    assert(vector >> 4u8 > 0u8 ==> vector >= 16u8) by (bit_vector);
                }
                assert(vector >= 16);
            }
            lemma_queued(rec, f, i, e);
            let h = held(rec, f);
            let (x, z) = (s.vp(v), t.vp(v));
            assert(y.regs == side_regs(injected(h, e), p.after));
            assert(x.regs == side_regs(h, p.before));
            lemma_injected_apart(h, h, e);
            lemma_side_apart(injected(h, e), h, p.after);
            lemma_side_apart(h, h, p.before);
            lemma_injected_apart(x.regs, h, e);
            lemma_split(z.regs, y.regs);
            assert(u.vp(v) == y);
        },
    }
    e
}

} // verus!
