// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Destination-based VMM interrupts to setup records or finalized slot-owned APIC sides.

pub use hv_partition::ports::interrupt::Receipts;
use hv_partition::ports::interrupt::{FinalizedInterrupts, Kind, Request, SetupInterrupts};
#[cfg(verus_only)]
use hv_partition::ports::spec::stage_b;
use hv_partition::ports::vps::Vps;
use hv_shootdown::partition::Kick;
#[cfg(verus_only)]
use hv_spec::hypercall::InterruptKind;
#[cfg(verus_only)]
use hv_spec::hypercall::interrupt::{
    delivered, input_valid, lint_receipt, named, proofs::flags, results, woken,
};
#[cfg(verus_only)]
use hv_spec::prim::VpRef;
#[cfg(verus_only)]
use hv_spec::state::Phase::{Finalized, Setup};
use hv_spec::state::{Partition, Receipt};
use hv_virt::block::ControlBlock;
use hv_vlapic::local::Pin;
use hv_vlapic::vlapic::Destination;
use vstd::prelude::*;

use super::{Blocks, Children, Record, Records};
use crate::apic::Activity;
#[cfg(verus_only)]
use crate::apic::{activity_view, view_of};
use crate::directory::interrupt::{Fixed, Outcome, Trace};
use crate::directory::ipi::{empty_wake, mark_wake};
#[cfg(verus_only)]
use crate::directory::{MAX_VPS, ipi::spec::bits};

mod lowest;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

#[derive(Clone, Copy)]
enum Delivery {
    Fixed { vector: u8, level: bool },
    Nmi,
    Pin(Pin),
}

fn checked_fixed(q: Request) -> (f: Fixed)
    requires
        16 <= q.vector <= 255,
    ensures
        f.dest == q.dest,
        f.logical == q.logical,
        f.vector == q.vector,
        f.level == q.level,
{
    Fixed { dest: q.dest, logical: q.logical, vector: q.vector as u8, level: q.level }
}

impl<
    B: ControlBlock + 'static,
    M: Records<Record<B>> + Blocks<B> + 'static,
> SetupInterrupts for Children<B, M> {
    fn deliver_setup_interrupt(&mut self, p: u16, q: Request, part: Ghost<Partition>) -> Option<
        (Outcome, Ghost<Receipts>),
    > {
        if !q.valid() {
            return None;
        }
        let r = match q.kind {
            Kind::Fixed | Kind::LowestPriority => {
                let fixed = checked_fixed(q);
                if matches!(q.kind, Kind::LowestPriority) {
                    return Some(self.deliver_setup_lowest(p, fixed, part));
                }
                self.deliver_setup_fixed(p, fixed, part)
            },
            Kind::Nmi => self.deliver_setup_nmi(p, q.dest, q.logical, part),
            Kind::Lint0 => self.deliver_setup_pin(p, q.dest, Pin::Lint0, part),
            Kind::Lint1 => self.deliver_setup_pin(p, q.dest, Pin::Lint1, part),
        };
        proof {
            proofs::lemma_all_named(part@, q@, r.1@);
        }
        Some(r)
    }
}

impl<
    B: ControlBlock + 'static,
    M: Records<Record<B>> + Blocks<B> + 'static,
> FinalizedInterrupts for Children<B, M> {
    type Trace = Trace;

    open spec fn observed(&self, p: u16, q: Request, t: Trace, out: Outcome) -> bool {
        self.finalized_scan(p, q, t, out) && t.destinations(q@, out)
    }

    fn scan_interrupt<K: Kick>(&self, p: u16, cpu: u64, q: Request, kicks: &K) -> (
        Outcome,
        Ghost<Trace>,
    ) {
        let (out, _visits) = match q.kind {
            Kind::Fixed | Kind::LowestPriority => {
                let f = checked_fixed(q);
                if matches!(q.kind, Kind::LowestPriority) {
                    let r = self.directory.deliver_lowest(p as u64, cpu, f, kicks);
                    proof {
                        self.directory.lemma_destinations(p as u64, q, r.1@, r.0);
                    }
                    return r;
                }
                self.directory.deliver_fixed(p as u64, cpu, f, kicks)
            },
            Kind::Nmi => self.directory.deliver_nmi(p as u64, cpu, q.dest, q.logical, kicks),
            Kind::Lint0 => self.directory.deliver_pin(p as u64, cpu, q.dest, Pin::Lint0, kicks),
            Kind::Lint1 => self.directory.deliver_pin(p as u64, cpu, q.dest, Pin::Lint1, kicks),
        };
        let ghost trace = Trace { visits: _visits@, receiver: None };
        proof {
            self.directory.lemma_destinations(p as u64, q, trace, out);
        }
        (out, Ghost(trace))
    }
}

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    /// Validate a request supplied directly to the port before observing any receiver.
    pub fn deliver_finalized_interrupt<K: Kick>(
        &self,
        p: u16,
        cpu: u64,
        q: Request,
        kicks: &K,
    ) -> (r: Option<(Outcome, Ghost<Trace>)>)
        requires
            self.wf(),
            self.phase(p as nat) == Some(Finalized),
            cpu < self.cpus(),
            forall|i: nat| #[trigger]
                self.vps(p as nat).contains_key(i) ==> stage_b(self.vps(p as nat)[i]),
        ensures
            r is Some <==> input_valid(q@.kind, q.logical, q.vector as nat),
            r matches Some((out, trace)) ==> self.finalized_scan(p, q, trace@, out),
            r matches Some((out, trace)) ==> trace@.destinations(q@, out),
    {
        if !q.valid() {
            return None;
        }
        Some(self.scan_interrupt(p, cpu, q, kicks))
    }

    /// Pulse the claimed side itself; its LVT, not the request, supplies the vector and receipt.
    fn receive_setup_pin(&mut self, p: u16, i: u32, pin: Pin) -> (r: (
        Option<Activity>,
        Ghost<(nat, Receipt)>,
    ))
        requires
            old(self).wf(),
            old(self).phase(p as nat) == Some(Setup),
            old(self).vps(p as nat).contains_key(i as nat),
            stage_b(old(self).vps(p as nat)[i as nat]),
        ensures
            final(self).wf(),
            spec::framed(old(self), final(self), p as nat),
            ({
                let vp = old(self).vps(p as nat)[i as nat];
                let target = VpRef { partition: p as nat, index: i as nat };
                let (vector, receipt) = r.1@;
                let ev = crate::apic::pin::spec::vmm(vector);
                let after = hv_spec::env::received(vp, target, ev, receipt);
                &&& lint_receipt(vp, pin@, vector, receipt)
                &&& (r.0 is None) == (receipt is Dropped)
                &&& r.0 matches Some(a) ==> activity_view(a) == vp.activity
                &&& final(self).vps(p as nat) == old(self).vps(p as nat).insert(i as nat, after)
            }),
    {
        let ghost before = *self;
        let ghost vp = before.vps_of(p as nat)[i as nat];
        let ghost target = VpRef { partition: p as nat, index: i as nat };
        proof {
            assert(before.part_wf(p as nat));
            assert(before.present(p as nat, i as nat));
            assert(before.entry_wf(p as nat, i as nat));
            super::proofs::lemma_key_range(p as nat, i as nat, before.phases@.len());
            reveal(super::spec::side_wf);
            reveal(super::spec::side_view);
        }
        let e = self.entries[super::key(p, i)].as_mut().unwrap();
        let c = e.claim.as_mut().unwrap();
        let ghost rec = c.record();
        let mut l = c.get_mut().take_side().unwrap();
        let ghost first = l;
        let (activity, Ghost(actual)) = l.pulse(pin, Ghost(target));
        let ghost t = crate::apic::pin::proofs::lemma_setup(vp, target, first, l, pin@, actual);
        let ghost after = hv_spec::env::received(vp, target, crate::apic::pin::spec::vmm(t.0), t.1);
        let ghost side = Some(l);
        proof {
            super::regs::spec::lemma_agrees_names(vp, after, e.limits.features, rec);
            crate::apic::lemma_sourced_events(l.events@, p as nat);
        }
        c.get_mut().set_side(Some(l));
        self.vps = Ghost(
            before.vps@.insert(p as nat, before.vps_of(p as nat).insert(i as nat, after)),
        );
        proof {
            super::proofs::lemma_side_moved::<B, M>(rec, side);
            super::proofs::lemma_side_agrees(rec, side);
            Self::lemma_held_frame(before, *self);
            assert(self.entry_wf(p as nat, i as nat));
            Self::lemma_entry_changed(before, *self, p as nat, i as nat, after);
            Self::lemma_keeps_writers_kept(before, *self);
        }
        (activity, Ghost(t))
    }

    fn setup_receiver(
        &self,
        p: u16,
        i: u32,
        dest: u64,
        logical: bool,
        msg: Delivery,
        Ghost(part): Ghost<Partition>,
    ) -> (r: Option<Activity>)
        requires
            self.wf(),
            self.phase(p as nat) == Some(Setup),
            self.vps(p as nat).contains_key(i as nat) == part.vps.contains_key(i as nat),
            part.vps.contains_key(i as nat) ==> self.vps(p as nat)[i as nat] == part.vps[i as nat]
                && stage_b(part.vps[i as nat]),
        ensures
            (r is Some) == named(part, msg.kind(), dest, logical).contains(i as nat),
            r matches Some(a) ==> activity_view(a) == part.vps[i as nat].activity,
    {
        if !self.exists(p, i) {
            return None;
        }
        proof {
            assert(self.part_wf(p as nat));
            assert(self.entry_wf(p as nat, i as nat));
            reveal(super::spec::side_wf);
            reveal(super::spec::side_view);
        }
        let l = self.record(p, i).side.as_ref().unwrap();
        let d = if matches!(msg, Delivery::Pin(_)) {
            Destination::Pin(dest)
        } else if logical {
            Destination::Logical(dest)
        } else {
            Destination::Physical(dest)
        };
        proof {
            l.vlapic.lemma_ids();
            super::proofs::lemma_interrupt_destination(
                part,
                i as nat,
                view_of(Some(*l))->Some_0,
                msg.kind(),
                dest,
                logical,
            );
        }
        if l.vlapic.is_destination(d) {
            Some(l.activity)
        } else {
            None
        }
    }

    /// Deliver a bus NMI to the matching claimed records. No VP can run or need a kick in setup.
    pub fn deliver_setup_nmi(
        &mut self,
        p: u16,
        dest: u64,
        logical: bool,
        Ghost(part): Ghost<Partition>,
    ) -> (r: (Outcome, Ghost<Receipts>))
        requires
            old(self).wf(),
            old(self).phase(p as nat) == Some(Setup),
            part.apic,
            part.phase is Setup,
            old(self).vps(p as nat) == part.vps,
            forall|i: nat| #[trigger] part.vps.contains_key(i) ==> stage_b(part.vps[i]),
        ensures
            final(self).wf(),
            spec::framed(old(self), final(self), p as nat),
            forall|vector: nat, level: bool| #[trigger]
                results(part, InterruptKind::Nmi, vector, level, logical, dest, r.1@),
            final(self).vps(p as nat) == delivered(part, p as nat, r.1@).vps,
            bits(r.0.wake) == flags(woken(part, r.1@), MAX_VPS as nat),
            r.0.empty_destination == r.1@.dom().is_empty(),
    {
        self.deliver_setup(p, dest, logical, Delivery::Nmi, Ghost(part))
    }

    /// Deliver the fixed vector to every matching setup VP. Named drops count as receivers,
    /// but only a matched, halted VP that accepted the vector needs waking.
    pub fn deliver_setup_fixed(&mut self, p: u16, q: Fixed, Ghost(part): Ghost<Partition>) -> (r: (
        Outcome,
        Ghost<Receipts>,
    ))
        requires
            old(self).wf(),
            old(self).phase(p as nat) == Some(Setup),
            part.apic,
            part.phase is Setup,
            old(self).vps(p as nat) == part.vps,
            forall|i: nat| #[trigger] part.vps.contains_key(i) ==> stage_b(part.vps[i]),
            q.vector >= 16,
        ensures
            final(self).wf(),
            spec::framed(old(self), final(self), p as nat),
            results(part, InterruptKind::Fixed, q.vector as nat, q.level, q.logical, q.dest, r.1@),
            final(self).vps(p as nat) == delivered(part, p as nat, r.1@).vps,
            bits(r.0.wake) == flags(woken(part, r.1@), MAX_VPS as nat),
            r.0.empty_destination == r.1@.dom().is_empty(),
    {
        self.deliver_setup(
            p,
            q.dest,
            q.logical,
            Delivery::Fixed { vector: q.vector, level: q.level },
            Ghost(part),
        )
    }

    /// Pulse every setup VP with this full physical APIC ID, including APICs off the bus.
    pub fn deliver_setup_pin(
        &mut self,
        p: u16,
        dest: u64,
        pin: Pin,
        Ghost(part): Ghost<Partition>,
    ) -> (r: (Outcome, Ghost<Receipts>))
        requires
            old(self).wf(),
            old(self).phase(p as nat) == Some(Setup),
            part.apic,
            part.phase is Setup,
            old(self).vps(p as nat) == part.vps,
            forall|i: nat| #[trigger] part.vps.contains_key(i) ==> stage_b(part.vps[i]),
        ensures
            final(self).wf(),
            spec::framed(old(self), final(self), p as nat),
            forall|vector: nat, level: bool| #[trigger]
                results(part, InterruptKind::Lint { pin: pin@ }, vector, level, false, dest, r.1@),
            final(self).vps(p as nat) == delivered(part, p as nat, r.1@).vps,
            bits(r.0.wake) == flags(woken(part, r.1@), MAX_VPS as nat),
            r.0.empty_destination == r.1@.dom().is_empty(),
    {
        self.deliver_setup(p, dest, false, Delivery::Pin(pin), Ghost(part))
    }

    fn deliver_setup(
        &mut self,
        p: u16,
        dest: u64,
        logical: bool,
        msg: Delivery,
        Ghost(part): Ghost<Partition>,
    ) -> (r: (Outcome, Ghost<Receipts>))
        requires
            old(self).wf(),
            old(self).phase(p as nat) == Some(Setup),
            old(self).vps(p as nat) == part.vps,
            forall|i: nat| #[trigger] part.vps.contains_key(i) ==> stage_b(part.vps[i]),
            msg matches Delivery::Fixed { vector, .. } ==> vector >= 16,
        ensures
            final(self).wf(),
            spec::framed(old(self), final(self), p as nat),
            forall|vector: nat, level: bool|
                !(msg is Fixed) || (vector == msg.vector() && level == msg.level())
                    ==> #[trigger] results(part, msg.kind(), vector, level, logical, dest, r.1@),
            final(self).vps(p as nat) == delivered(part, p as nat, r.1@).vps,
            bits(r.0.wake) == flags(woken(part, r.1@), MAX_VPS as nat),
            r.0.empty_destination == r.1@.dom().is_empty(),
    {
        let ghost before = *self;
        let ghost mut took = Receipts::empty();
        let end = self.tops[p as usize];
        proof {
            assert(self.part_wf(p as nat));
            assert forall|j: nat| #[trigger] part.vps.contains_key(j) implies j < end by {
                assert(self.present(p as nat, j));
            }
        }
        let mut out = Outcome { wake: empty_wake(), empty_destination: true };
        proof {
            assert(bits(out.wake) =~= flags(woken(part, took), MAX_VPS as nat));
            assert(took.dom() =~= named(part, msg.kind(), dest, logical).filter(|j: nat| j < 0));
        }
        let mut i: u32 = 0;
        while i < end
            invariant
                self.wf(),
                spec::framed(&before, self, p as nat),
                self.phase(p as nat) == Some(Setup),
                i <= end <= MAX_VPS,
                forall|j: nat| #[trigger]
                    part.vps.contains_key(j) ==> j < end && stage_b(part.vps[j]),
                msg matches Delivery::Fixed { vector, .. } ==> vector >= 16,
                spec::visited(part, msg, dest, logical, i as nat, took),
                spec::applied(part, p as nat, took, self.vps(p as nat), out),
            decreases end - i,
        {
            let ghost vps = self.vps(p as nat);
            let ghost prev = out;
            let receiver = self.setup_receiver(p, i, dest, logical, msg, Ghost(part));
            if let Some(activity) = receiver {
                let (accepted, Ghost(t)) = match msg {
                    Delivery::Nmi => {
                        // In setup the receiver has no runner to kick.
                        let Ghost(hit) = self.assert(p, i, 2, 0);
                        (Some(activity), Ghost((msg.vector(), hit.1)))
                    },
                    Delivery::Fixed { vector, level } => {
                        let (a, Ghost(receipt)) = self.receive_setup_fixed(p, i, vector, level);
                        (a, Ghost((vector as nat, receipt)))
                    },
                    Delivery::Pin(pin) => self.receive_setup_pin(p, i, pin),
                };
                out.empty_destination = false;
                if matches!(accepted, Some(Activity::Halted)) {
                    mark_wake(&mut out.wake, i as u64);
                }
                proof {
                    proofs::lemma_record(
                        part,
                        p as nat,
                        took,
                        i as nat,
                        t,
                        vps,
                        prev,
                        self.vps(p as nat),
                        out,
                    );
                    took = took.insert(i as nat, t);
                }
            }
            proof {
                assert(took.dom() =~= named(part, msg.kind(), dest, logical).filter(
                    |j: nat| j < i + 1,
                ));
            }
            i += 1;
        }
        if out.empty_destination {
            self.directory.count_empty_destination(p as u64);
        }
        proof {
            proofs::lemma_finish(
                part,
                p as nat,
                msg,
                dest,
                logical,
                end as nat,
                took,
                self.vps(p as nat),
                out,
            );
        }
        (out, Ghost(took))
    }
}

} // verus!
