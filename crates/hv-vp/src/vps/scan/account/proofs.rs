// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_partition::ports::interrupt::finalized::settles;
use hv_partition::ports::interrupt::{Kind, Request as PortRequest};
use hv_partition::ports::spec::stage_b;
use hv_partition::ports::vps::Vps;
use hv_spec::abi::apic::{apic_of, base, software_enabled, vlapic_names, x2apic};
use hv_spec::env::{fixed_receipt, received};
use hv_spec::exit::NMI_VECTOR;
use hv_spec::hypercall::InterruptKind;
use hv_spec::hypercall::interrupt::proofs::lemma_icr;
use hv_spec::hypercall::interrupt::scan::Request;
use hv_spec::hypercall::interrupt::{addressed, fits, input_valid, names};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, Phase, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::event::spec::pic_alone;
use hv_vlapic::local::Pin;
use hv_vlapic::vlapic::Destination;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::{held_request, seen, take, visit};
use crate::apic::history::{LocalView, grows, keeps};
use crate::apic::pin::{proofs as pin_proofs, spec::vmm};
use crate::apic::regs::fold::lemma_side_regs;
use crate::apic::send::proofs::lemma_owned_fixed;
use crate::apic::send::{Pend, Receipt};
use crate::apic::{from_child, lemma_sourced_events, sourced};
use crate::directory::Records;
use crate::directory::interrupt::Route;
use crate::directory::slot::addressed::spec::{agrees, at};
use crate::directory::slot::scan::spec::held;
use crate::record::Record;
use crate::vps::proofs::lemma_from_child;
use crate::vps::scan::Held;
use crate::vps::scan::spec::woke;
use crate::vps::{Blocks, Children};

verus! {

/// The VP that a hold found, `seen(v, b)`, from the port's view `v` of a VP of partition `p`, and
/// the side `b` at the hold's start, which any VP reads back once it overlays it (`agrees`, `at`), is
/// `v` once other CPUs ran (`settles`), and has `b`'s vLAPIC, pending events and activity, as a
/// hold's start needs (`Visit::starts_at`), but that one shut down stays so, with a side that isn't
/// halted. Restates the overlay of `vps::addressed`'s `lemma_view`, which is private there.
pub proof fn lemma_seen(v: Vp, b: LocalView, p: nat)
    requires
        forall|e: Event| #[trigger] v.events.contains(e) ==> from_child(e, p),
        sourced(b.events, p),
        agrees(at(v, b), b),
        v.activity is Shutdown ==> grows(v.events, b.events) && !(b.activity is Halted),
    ensures
        ({
            let x = seen(v, b);
            &&& settles(v, x, p)
            &&& agrees(x, b)
            &&& x.activity == b.activity || (x.activity is Shutdown && !(b.activity is Halted))
            &&& pic_alone(x.events, None)
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    let x = seen(v, b);
    lemma_side_regs(v.regs, b);
    lemma_sourced_events(b.events, p);
    assert(v.events.filter(|e: Event| e.source is Pic) =~= Set::<Event>::empty());
    assert(x.events =~= b.events);
    assert(x.regs.remove_keys(vlapic_names()) =~= v.regs.remove_keys(vlapic_names()));
    lemma_from_child(x.events, p);
}

/// Destination `dest`, logical if `logical`, names VP `x` on the APIC bus by its own registers, as
/// hv-spec's `addressed` does. Restates `directory::interrupt`'s, which is private there.
proof fn lemma_bus_destination(x: Vp, dest: u64, logical: bool)
    ensures
        ({
            let d = if logical {
                Destination::Logical(dest)
            } else {
                Destination::Physical(dest)
            };
            d.names(base(x.regs), apic_of(x)) == addressed(x, dest, logical)
        }),
{
    reveal(addressed);
    if x2apic(x.regs) && fits(dest, true) {
        lemma_icr(dest, logical, true);
    }
}

/// Hold `h` of VP `vp`, whose side's history's instance is `inst`, along the bus route of `pend` to
/// model request `q`'s destination, observes `q` at the VP that it found, `x`, as hv-spec's step
/// does (`Visit::observation`), with the wake that its receipt reports (`woke`), as the directory's
/// scan's holds do (`Directory::lemma_bus_observation`). A named fixed drop takes `Dropped`.
pub proof fn lemma_bus_hold(inst: InstanceId, vp: VpRef, pend: Pend, q: Request, h: Held, x: Vp)
    requires
        match pend {
            Pend::Nmi => q.kind is Nmi,
            Pend::Fixed { vector, level } => q.kind is Fixed && vector >= 16 && q.vector
                == vector as nat && q.level == level,
            _ => false,
        },
        held(
            inst,
            vp,
            Route::Bus { dest: q.dest, logical: q.logical, pend },
            Some(h.receipt),
            h.entries,
            h.pin,
        ),
        visit(h).starts_at(x),
        pic_alone(x.events, None),
    ensures
        visit(h).observation(x, vp, q, visit(h).bus_take(pend), woke(h.receipt), None),
{
    let v = visit(h);
    let (b, a) = (h.entries.0.value()->Some_0, h.entries.1.value()->Some_0);
    let pics = x.events.filter(|e: Event| e.source is Pic);
    lemma_bus_destination(x, q.dest, q.logical);
    reveal(Request::allows);
    assert(x.events =~= b.events.union(pics));
    if !(v.result is NotNamed) {
        match pend {
            Pend::Fixed { vector, level } => {
                let took = match v.result {
                    Receipt::Taken(act) => Some(act),
                    _ => None,
                };
                // The receipt reads only the VP's registers, and keeps its own activity, so the
                // shared lemma's VP has the side's activity, which may not be the VP's.
                lemma_owned_fixed(Vp { activity: b.activity, ..x }, vp, b, a, vector, level, took);
                reveal(fixed_receipt);
            },
            Pend::Nmi => {
                assert(x.events.insert(vmm(NMI_VECTOR)) =~= a.events.union(pics));
            },
            _ => {},
        }
        let t = v.bus_take(pend)->Some_0;
        let y = received(x, vp, vmm(t.0), t.1);
        assert(y.events.filter(|e: Event| e.source is Pic) =~= pics);
    }
}

/// Hold `h` of VP `vp`, whose side's history's instance is `inst`, of a pulse at `pin` to model
/// request `q`'s destination, observes `q` at the VP that it found, `x`, as hv-spec's step does
/// (`Visit::observation`), with the wake that its receipt reports (`woke`), as the directory's
/// scan's holds do (`Directory::lemma_pin_observation`).
pub proof fn lemma_pin_hold(inst: InstanceId, vp: VpRef, pin: Pin, q: Request, h: Held, x: Vp)
    requires
        q.kind == (InterruptKind::Lint { pin: pin@ }),
        !q.logical,
        held(inst, vp, Route::Pin { dest: q.dest, pin }, Some(h.receipt), h.entries, h.pin),
        visit(h).starts_at(x),
        pic_alone(x.events, None),
    ensures
        visit(h).observation(x, vp, q, visit(h).pin_take(pin), woke(h.receipt), None),
{
    reveal(Request::allows);
    if let Some(r) = h.pin {
        let (b, a) = (h.entries.0.value()->Some_0, h.entries.1.value()->Some_0);
        pin_proofs::lemma_model(x, vp, b, a, pin@, r);
        pin_proofs::lemma_pic_events(x.events, vp, a.apic, r);
    }
}

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    /// The hold of stage B VP `i` of finalized partition `p` along `route`, `h`, found the VP
    /// `seen`, which is the port's view `v` once other CPUs ran (`settles`), as a hold's start needs
    /// (`Visit::starts_at`). A view shut down is parked shut, or held by the lock holder, so the
    /// port's seal of the side is sealed, and the side kept the port's mark, which isn't halted.
    pub(in crate::vps) proof fn lemma_found(&self, p: nat, route: Route, i: nat, h: Held)
        requires
            self.wf(),
            self.phase(p) == Some(Phase::Finalized),
            self.vps_of(p).contains_key(i),
            stage_b(self.vps_of(p)[i]),
            self.member_held(p, route, i, h),
        ensures
            h.entries.0.value() is Some,
            ({
                let v = self.vps_of(p)[i];
                let x = seen(v, h.entries.0.value()->Some_0);
                &&& settles(v, x, p)
                &&& visit(h).starts_at(x)
                &&& pic_alone(x.events, None)
            }),
    {
        let (e, v) = (self.entry(p, i), self.vps_of(p)[i]);
        let b = h.entries.0.value()->Some_0;
        assert(self.part_wf(p));
        assert(self.present(p, i));
        assert(self.entry_wf(p, i));
        if v.activity is Shutdown {
            assert(keeps(e.mark@.value(), b));
        }
        lemma_seen(v, b, p);
    }

    /// The hold of stage B VP `i` of finalized partition `p` for valid request `q`, `h`, in hv-spec's
    /// terms: it found the VP `seen`, the port's view `v` once other CPUs ran (`settles`), and
    /// observed `q` there as hv-spec's step at the VP does (`Visit::observation`), with the receipt
    /// that it took (`take`) and the wake that the scan reports (`woke`). A lowest-priority hold
    /// observes a fixed interrupt (`held_request`), and took it exactly if `q` names the VP and its
    /// vLAPIC is software-enabled.
    pub(in crate::vps) proof fn lemma_account(&self, p: u16, q: PortRequest, i: nat, h: Held)
        requires
            self.wf(),
            self.phase(p as nat) == Some(Phase::Finalized),
            input_valid(q@.kind, q.logical, q.vector as nat),
            self.vps_of(p as nat).contains_key(i),
            stage_b(self.vps_of(p as nat)[i]),
            self.member_held(p as nat, Route::of(q), i, h),
        ensures
            h.entries.0.value() is Some,
            ({
                let v = self.vps_of(p as nat)[i];
                let x = seen(v, h.entries.0.value()->Some_0);
                let vp = VpRef { partition: p as nat, index: i };
                &&& settles(v, x, p as nat)
                &&& visit(h).observation(x, vp, held_request(q), take(q, h), woke(h.receipt), None)
                &&& q.kind is LowestPriority ==> (h.receipt is Taken) == (names(
                    x,
                    q@.kind,
                    q.dest,
                    q.logical,
                ) && software_enabled(x.regs))
            }),
    {
        let route = Route::of(q);
        let inst = self.entry(p as nat, i).slot.apic_id();
        let vp = VpRef { partition: p as nat, index: i };
        let x = seen(self.vps_of(p as nat)[i], h.entries.0.value()->Some_0);
        self.lemma_found(p as nat, route, i, h);
        match q.kind {
            Kind::Fixed | Kind::LowestPriority => {
                let pend = Pend::Fixed { vector: q.vector as u8, level: q.level };
                lemma_bus_hold(inst, vp, pend, held_request(q), h, x);
                if q.kind is LowestPriority {
                    lemma_bus_destination(x, q.dest, q.logical);
                    let svr = apic_of(x).ints.svr;
                    assert((svr & 0x100u32 == 0) == ((svr as u64) & (1u64 << 8) == 0))
                        by (bit_vector);
                }
            },
            Kind::Nmi => lemma_bus_hold(inst, vp, Pend::Nmi, q@, h, x),
            Kind::Lint0 => lemma_pin_hold(inst, vp, Pin::Lint0, q@, h, x),
            Kind::Lint1 => lemma_pin_hold(inst, vp, Pin::Lint1, q@, h, x),
        }
    }
}

} // verus!
