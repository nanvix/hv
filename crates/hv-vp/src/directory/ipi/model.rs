// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a stage B VP's IPI does to each of its receivers is hv-spec's `Ipi` step (`env::ipi`),
//! which `system::Step` has for one receiver: `lemma_delivered` says it of one delivery, and
//! `lemma_sent` of each delivery of an ICR that `Directory::send_ipi` sent. Which VPs receive an
//! ICR is `Directory::sent`'s to say, by hv-hwspec's rules for each form of destination: hv-spec
//! leaves it open, as the VP that runs on a CPU may send any VP of its partition an IPI. That
//! `send_ipi` delivers to no other VP is its code.

use hv_hwspec::apic::icr_vector;
use hv_hwspec::lapic::ipi::{Delivery, delivery};
use hv_spec::env::{fixed_receipt, ipi, ipi_event, latch};
use hv_spec::invariant::{inv_pic, pics_alone};
use hv_spec::prim::{CpuId, VpRef};
use hv_spec::state::{Receipt, State, Vp};
use hv_spec::system::IpiKind;
use hv_virt::block::ControlBlock;
use vstd::prelude::*;

use super::spec::receipt;
use super::{Directory, Records, Trace};
use crate::apic::regs::spec::side_regs;
use crate::apic::send::proofs::{lemma_fixed_taken, lemma_latch_apart};
use crate::apic::send::spec::{decoded, observed};
use crate::apic::send::{Entries, Pend, Sender};
use crate::directory::slot::addressed::proofs::{lemma_agrees, lemma_written_side};
use crate::directory::slot::addressed::spec::at;
use crate::record::Record;
use crate::switch::stage_b::side::models;

verus! {

/// The kind of hv-spec's step for an IPI that delivers `p`.
pub open spec fn kind_of(p: Pend) -> IpiKind {
    match p {
        Pend::Fixed { vector, .. } => IpiKind::Fixed { vector },
        Pend::Nmi => IpiKind::Nmi,
        Pend::Init => IpiKind::Init,
        Pend::Sipi { vector } => IpiKind::Sipi { vector },
    }
}

/// The kind of hv-spec's step that ICR value `icr` makes at each of its receivers, in x2APIC mode
/// (if `x2apic`) or in xAPIC mode, by the delivery modes of hv-hwspec's model: a fixed or
/// lowest-priority IPI and a SIPI have the ICR's vector. An SMI, a reserved mode, and an INIT level
/// de-assert, level 0 (bit 14) with the level trigger mode (bit 15), make no step. It doesn't use
/// hv-vp's own reading of the ICR (`decoded`), which `lemma_kind` checks against it.
pub open spec fn kind(icr: u64, x2apic: bool) -> Option<IpiKind> {
    let vector = icr_vector(icr) as u8;
    match delivery(icr, x2apic) {
        Some(Delivery::Fixed) | Some(Delivery::LowestPriority) => Some(IpiKind::Fixed { vector }),
        Some(Delivery::Nmi) => Some(IpiKind::Nmi),
        Some(Delivery::Init) if icr & 0xc000 != 0x8000 => Some(IpiKind::Init),
        Some(Delivery::StartUp) => Some(IpiKind::Sipi { vector }),
        _ => None,
    }
}

/// What hv delivers for an ICR value (`decoded`) is of the kind that the ICR's step has, and hv
/// delivers nothing exactly where the ICR makes no step.
pub proof fn lemma_kind(icr: u64, x2apic: bool)
    ensures
        kind(icr, x2apic) == match decoded(icr, x2apic) {
            Some(p) => Some(kind_of(p)),
            None => None,
        },
{
}

/// One delivery `p` to stage B VP `vp`, of an IPI from the VP that runs on `cpu`, is hv-spec's
/// `Ipi` step. The delivery's hold found the receiver's APIC side as `e.0`, and left it as `e.1`
/// (`receipt`). The step takes any state whose VP `vp` has the side that the hold found (`at`) to
/// the state whose VP `vp` has the side that the hold left. Nothing else of the VP changes, and
/// nothing else of the state. `t` is the model's receipt.
///
/// The proof covers these states of the receiver, as the delivery finds it:
/// - **Fixed, or lowest priority:**
///   - its APIC is globally disabled: it drops the interrupt;
///   - software-disabled: it drops a legal vector, and records an illegal one, 0 to 15, as an
///     error, with no error interrupt;
///   - enabled: it requests a legal vector, whether or not that pends already, and records an
///     illegal one, with the error interrupt if it's the first error since the last ESR write, and
///     the LVT error entry isn't masked and has a legal vector.
/// - **NMI:** its APIC is globally disabled, and drops it; or it isn't, software-disabled or not,
///   whether or not an NMI pends already.
/// - **INIT:** any state of its APIC, globally disabled included, with and without a latched INIT,
///   and with and without a latched SIPI, which the INIT drops.
/// - **SIPI:** any state of its APIC, with and without a latched INIT, which stays, and with and
///   without a latched SIPI, which stays in place of the new one.
///
/// In every one of them, the receiver may be parked, asleep (halted, or waiting for a SIPI),
/// running on another CPU, or shut down, and it may be the sender itself: `pre` is any state with
/// the VP. Neither what the hold delivers nor hv-spec's step depends on the VP's activity or its
/// run state, and both leave these as they are. The hold only reports the activity, for `send_ipi`
/// to name the VPs to wake. The VP's PIC event stays apart, given that its vector is an external
/// interrupt's (hv-spec's `inv_pic`).
pub proof fn lemma_delivered(pre: State, cpu: CpuId, vp: VpRef, p: Pend, e: Entries) -> (t: Receipt)
    requires
        pre.cpus.contains_key(cpu),
        pre.running(cpu).partition == vp.partition,
        pre.has_vp(vp),
        pre.partitions[vp.partition].apic,
        inv_pic(pre),
        !(p matches Pend::Fixed { level: true, .. }),
        receipt(e, vp, Sender::Ipi(Ghost(pre.running(cpu))), p),
        e.0.value() matches Some(b) && pre.vp(vp) == at(pre.vp(vp), b),
    ensures
        e.1.value() matches Some(a) && ipi(
            pre,
            pre.with_vp(vp, at(pre.vp(vp), a)),
            cpu,
            vp,
            kind_of(p),
            t,
        ),
{
    let from = pre.running(cpu);
    let (x, b, a) = (pre.vp(vp), e.0.value()->Some_0, e.1.value()->Some_0);
    let event = ipi_event(from, kind_of(p));
    lemma_agrees(x, b);
    if observed(e.0.value(), Sender::Ipi(Ghost(from)), p, None) {
        reveal(fixed_receipt);
        Receipt::Dropped
    } else {
        match p {
            Pend::Fixed { vector, .. } => {
                lemma_fixed_taken(x, vp, event.source, b, a, vector, false);
                lemma_written_side(x.regs, a);
                Receipt::Fixed { apic: a.apic }
            },
            Pend::Nmi => {
                assert(x.events.insert(event) =~= at(x, a).events);
                assert(side_regs(x.regs, a) == side_regs(x.regs, b));
                Receipt::Pend
            },
            Pend::Init | Pend::Sipi { .. } => {
                reveal(pics_alone);
                lemma_latch_apart(x.events, event);
                assert(latch(x.events, event) =~= at(x, a).events);
                assert(side_regs(x.regs, a) == side_regs(x.regs, b));
                Receipt::Pend
            },
        }
    }
}

/// A delivery fits between the receiver's own holds, whose lemmas relate the model's VP to hv's by
/// `switch::stage_b::side::models`. A VP `x` that is record `rec`'s, with the APIC side that the
/// delivery's hold found and the PIC's vector `pic`, meets `lemma_delivered`'s premise, and the
/// step leaves it `rec`'s with the side that the hold left.
pub proof fn lemma_models_kept<B: ControlBlock>(
    x: Vp,
    rec: Record<B>,
    pic: Option<u8>,
    vp: VpRef,
    from: Sender,
    p: Pend,
    e: Entries,
)
    requires
        receipt(e, vp, from, p),
        e.0.value() matches Some(b) && models(x, rec, b, pic),
    ensures
        e.0.value() matches Some(b) && x == at(x, b),
        e.1.value() matches Some(a) && models(at(x, a), rec, a, pic),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (b, a) = (e.0.value()->Some_0, e.1.value()->Some_0);
    let regs = rec.view(x.events).regs;
    assert(regs == rec.view(rec.view_b(a, pic).events).regs);
    assert(side_regs(side_regs(regs, b), b) =~= side_regs(regs, b));
    assert(side_regs(side_regs(regs, b), a) =~= side_regs(regs, a));
    assert(at(x, b).events =~= x.events);
    assert(at(x, a).events =~= rec.view_b(a, pic).events);
}

/// Each delivery of the ICR that `Directory::send_ipi` sent for VP `s` of partition `p`, to a
/// receiver `t` of `log.receipts` whose slot still has its VP, is hv-spec's `Ipi` step from VP `s`,
/// which runs on `cpu`, of the kind that the ICR names (`kind`), as `lemma_delivered` says of one:
/// in whatever form the ICR names `t`, physical, logical, a broadcast, or a shorthand, and whatever
/// `t` does at that moment. The deliveries come one after the other, each in a hold of its own, so
/// `pre` is the state at this one's, not at the send's start. An ICR that makes no step has no
/// receiver (`lemma_kind`), and a slot that lost its VP since the scan takes nothing.
pub proof fn lemma_sent<R, M: Records<R>>(
    directory: &Directory<R, M>,
    p: u64,
    s: u8,
    icr: u64,
    x2apic: bool,
    wake: Seq<bool>,
    log: Trace,
    t: int,
    pre: State,
    cpu: CpuId,
) -> (r: Receipt)
    requires
        directory.sent(p, s, icr, x2apic, wake, log),
        log.receipts.dom().contains(t),
        pre.cpus.contains_key(cpu),
        pre.running(cpu) == (VpRef { partition: p as nat, index: s as nat }),
        pre.has_vp(VpRef { partition: p as nat, index: t as nat }),
        pre.partitions[p as nat].apic,
        inv_pic(pre),
        ({
            let x = pre.vp(VpRef { partition: p as nat, index: t as nat });
            log.receipts[t].0.value() matches Some(b) && x == at(x, b)
        }),
    ensures
        ({
            let vp = VpRef { partition: p as nat, index: t as nat };
            &&& kind(icr, x2apic) is Some
            &&& log.receipts[t].1.value() matches Some(a) && ipi(
                pre,
                pre.with_vp(vp, at(pre.vp(vp), a)),
                cpu,
                vp,
                kind(icr, x2apic)->Some_0,
                r,
            )
        }),
{
    let vp = VpRef { partition: p as nat, index: t as nat };
    lemma_kind(icr, x2apic);
    lemma_delivered(pre, cpu, vp, decoded(icr, x2apic)->Some_0, log.receipts[t])
}

} // verus!
