// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Destination-based fixed interrupts and NMIs from the VMM to a finalized child's slot-owned APIC sides.
//! Unlike a guest IPI, the VMM's interrupt matches and delivers in the same receiver hold.

use hv_abi_verus::vp::WakeSet;
use hv_shootdown::partition::Kick;
#[cfg(verus_only)]
use hv_spec::prim::VpRef;
use vstd::prelude::*;

use super::ipi::{empty_wake, mark_wake};
#[cfg(verus_only)]
use super::slot::spec::at_receiver;
use super::{Directory, MAX_VPS, Records};
use crate::apic::Activity;
use crate::apic::send::{Entries, Pend, Receipt};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A fixed 0303h request, with a vector checked by the caller.
#[derive(Clone, Copy)]
pub struct Fixed {
    pub dest: u64,
    pub logical: bool,
    pub vector: u8,
    pub level: bool,
}

pub struct Outcome {
    pub wake: WakeSet,
    /// True only when no destination matched, not when every named receiver dropped the vector.
    pub empty_destination: bool,
}

/// Position `i` records slot `i`'s hold, including a miss at an empty slot.
pub ghost struct Visit {
    pub entries: Entries,
    pub result: Receipt<Activity>,
}

impl<R, M: Records<R>> Directory<R, M> {
    /// Broadcast or addressed fixed delivery. A software-disabled but named receiver drops it.
    pub fn deliver_fixed<K: Kick>(&self, p: u64, cpu: u64, q: Fixed, kicks: &K) -> (r: (
        Outcome,
        Ghost<Seq<Visit>>,
    ))
        requires
            self.wf(),
            p < self.len(),
            cpu < self.cpus(),
            q.vector >= 16,
        ensures
            r.1@.len() == MAX_VPS,
            self.fixed_scan(p, q, r.1@, r.0),
    {
        self.deliver_bus(
            p,
            cpu,
            q.dest,
            q.logical,
            Pend::Fixed { vector: q.vector, level: q.level },
            kicks,
        )
    }

    /// A 0303h NMI ignores the vector and trigger mode. Unlike a VP-addressed NMI, it must
    /// match a destination on the APIC bus; a matched receiver takes it regardless of its SVR.
    pub fn deliver_nmi<K: Kick>(&self, p: u64, cpu: u64, dest: u64, logical: bool, kicks: &K) -> (r:
        (Outcome, Ghost<Seq<Visit>>))
        requires
            self.wf(),
            p < self.len(),
            cpu < self.cpus(),
        ensures
            r.1@.len() == MAX_VPS,
            self.bus_scan(p, dest, logical, Pend::Nmi, r.1@, r.0),
    {
        self.deliver_bus(p, cpu, dest, logical, Pend::Nmi, kicks)
    }

    /// The caller keeps the finalized child's membership fixed. Each receiver matches and
    /// delivers under its own lock; only a taken receipt can kick a remote runner after release.
    fn deliver_bus<K: Kick>(
        &self,
        p: u64,
        cpu: u64,
        dest: u64,
        logical: bool,
        pend: Pend,
        kicks: &K,
    ) -> (r: (Outcome, Ghost<Seq<Visit>>))
        requires
            self.wf(),
            p < self.len(),
            cpu < self.cpus(),
            pend is Nmi || (pend matches Pend::Fixed { vector, .. } && vector >= 16),
        ensures
            r.1@.len() == MAX_VPS,
            self.bus_scan(p, dest, logical, pend, r.1@, r.0),
    {
        let mut out = Outcome { wake: empty_wake(), empty_destination: true };
        let ghost mut visits = Seq::<Visit>::empty();
        let mut i: u64 = 0;
        while i < MAX_VPS
            invariant
                self.wf(),
                p < self.len(),
                cpu < self.cpus(),
                pend is Nmi || (pend matches Pend::Fixed { vector, .. } && vector >= 16),
                i <= MAX_VPS,
                visits.len() == i,
                self.bus_scan(p, dest, logical, pend, visits, out),
            decreases MAX_VPS - i,
        {
            let vp = Ghost(VpRef { partition: p as nat, index: i as nat });
            let (r, _entries) = self.slot(p, i).deliver_to(vp, dest, logical, pend);
            let ghost before = out;
            let ghost visit = Visit { entries: _entries@, result: at_receiver(r) };
            if !matches!(r, Receipt::NotNamed) {
                out.empty_destination = false;
            }
            if r.wakes() {
                mark_wake(&mut out.wake, i);
            }
            if let Receipt::Taken(d) = r {
                match d.runner {
                    Some(other) if other != cpu => kicks.kick(other as usize),
                    _ => {},
                }
            }
            proof {
                proofs::lemma_visit(self, p, dest, logical, pend, visits, visit, before, out);
                visits = visits.push(visit);
            }
            i += 1;
        }
        if out.empty_destination {
            self.entries[p as usize].empty_destinations.add(1);
        }
        (out, Ghost(visits))
    }
}

} // verus!
