// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Destination-based interrupts while the VP port still owns the child's APIC sides.

#[cfg(verus_only)]
use hv_partition::ports::spec::stage_b;
use hv_partition::ports::vps::Vps;
use hv_spec::hypercall::InterruptKind;
#[cfg(verus_only)]
use hv_spec::hypercall::interrupt::{delivered, named, proofs::flags, results, woken};
use hv_spec::prim::VpIndex;
#[cfg(verus_only)]
use hv_spec::state::Phase::Setup;
use hv_spec::state::{Partition, Receipt};
use hv_virt::block::ControlBlock;
use hv_vlapic::vlapic::Destination;
use vstd::prelude::*;

use super::{Blocks, Children, Record, Records};
use crate::apic::Activity;
#[cfg(verus_only)]
use crate::apic::{activity_view, view_of};
use crate::directory::interrupt::{Fixed, Outcome};
use crate::directory::ipi::{empty_wake, mark_wake};
#[cfg(verus_only)]
use crate::directory::{MAX_VPS, ipi::spec::bits};

mod lowest;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// Model output on the matched VPs: each event's vector and receipt.
pub type Receipts = Map<VpIndex, (nat, Receipt)>;

#[derive(Clone, Copy)]
enum Bus {
    Fixed { vector: u8, level: bool },
    Nmi,
}

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    fn setup_bus_receiver(
        &self,
        p: u16,
        i: u32,
        dest: u64,
        logical: bool,
        Ghost(part): Ghost<Partition>,
        Ghost(kind): Ghost<InterruptKind>,
    ) -> (r: Option<Activity>)
        requires
            self.wf(),
            self.phase(p as nat) == Some(Setup),
            !(kind is Lint),
            self.vps(p as nat).contains_key(i as nat) == part.vps.contains_key(i as nat),
            part.vps.contains_key(i as nat) ==> self.vps(p as nat)[i as nat] == part.vps[i as nat]
                && stage_b(part.vps[i as nat]),
        ensures
            (r is Some) == named(part, kind, dest, logical).contains(i as nat),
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
        let d = if logical {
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
                kind,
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
        self.deliver_setup_bus(p, dest, logical, Bus::Nmi, Ghost(part))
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
        self.deliver_setup_bus(
            p,
            q.dest,
            q.logical,
            Bus::Fixed { vector: q.vector, level: q.level },
            Ghost(part),
        )
    }

    fn deliver_setup_bus(
        &mut self,
        p: u16,
        dest: u64,
        logical: bool,
        msg: Bus,
        Ghost(part): Ghost<Partition>,
    ) -> (r: (Outcome, Ghost<Receipts>))
        requires
            old(self).wf(),
            old(self).phase(p as nat) == Some(Setup),
            old(self).vps(p as nat) == part.vps,
            forall|i: nat| #[trigger] part.vps.contains_key(i) ==> stage_b(part.vps[i]),
            msg matches Bus::Fixed { vector, .. } ==> vector >= 16,
        ensures
            final(self).wf(),
            spec::framed(old(self), final(self), p as nat),
            forall|vector: nat, level: bool|
                msg is Nmi || (vector == msg.vector() && level == msg.level())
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
                msg matches Bus::Fixed { vector, .. } ==> vector >= 16,
                spec::visited(part, msg, dest, logical, i as nat, took),
                spec::applied(part, p as nat, took, self.vps(p as nat), out),
            decreases end - i,
        {
            let ghost vps = self.vps(p as nat);
            let ghost prev = out;
            let receiver = self.setup_bus_receiver(
                p,
                i,
                dest,
                logical,
                Ghost(part),
                Ghost(msg.kind()),
            );
            if let Some(activity) = receiver {
                let (accepted, Ghost(receipt)) = match msg {
                    Bus::Nmi => (Some(activity), self.assert(p, i, 2)),
                    Bus::Fixed { vector, level } => self.receive_setup_fixed(p, i, vector, level),
                };
                out.empty_destination = false;
                if matches!(accepted, Some(Activity::Halted)) {
                    mark_wake(&mut out.wake, i as u64);
                }
                proof {
                    let t = (msg.vector(), receipt);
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
