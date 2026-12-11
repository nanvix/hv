// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bus interrupts and physical LINT pulses from the VMM to a finalized child's slot-owned APIC sides.
//! Unlike a guest IPI, the VMM's interrupt matches and delivers in the same receiver hold.

use hv_abi_verus::vp::WakeSet;
use hv_shootdown::partition::Kick;
#[cfg(verus_only)]
use hv_spec::prim::VpRef;
use hv_vlapic::local::{Pin, PinReceipt};
use vstd::prelude::*;

use super::ipi::{empty_wake, mark_wake};
use super::slot::Received;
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

#[derive(Clone, Copy)]
pub enum Route {
    Bus { dest: u64, logical: bool, pend: Pend },
    Pin { dest: u64, pin: Pin },
}

impl Fixed {
    fn bus(self) -> (b: Route)
        ensures
            b == (Route::Bus {
                dest: self.dest,
                logical: self.logical,
                pend: Pend::Fixed { vector: self.vector, level: self.level },
            }),
    {
        Route::Bus {
            dest: self.dest,
            logical: self.logical,
            pend: Pend::Fixed { vector: self.vector, level: self.level },
        }
    }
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
    /// The actual LVT or direct pin result on a named pulse, even when it dropped.
    pub pin: Option<PinReceipt>,
}

pub ghost struct Trace {
    pub visits: Seq<Visit>,
    /// For lowest priority, the winner or the first disabled fallback; neither needs a second hold.
    pub receiver: Option<nat>,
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
        let (out, _trace) = self.deliver_scan(p, cpu, q.bus(), false, kicks);
        (out, Ghost(_trace@.visits))
    }

    /// Stop at the first named VP that takes the legal fixed vector, even if it did not wake.
    /// If all matches dropped it, the first is the receiver in its original, unchanged hold.
    pub fn deliver_lowest<K: Kick>(&self, p: u64, cpu: u64, q: Fixed, kicks: &K) -> (r: (
        Outcome,
        Ghost<Trace>,
    ))
        requires
            self.wf(),
            p < self.len(),
            cpu < self.cpus(),
            q.vector >= 16,
        ensures
            self.fixed_scan(p, q, r.1@.visits, r.0),
            spec::arbitrated(r.1@),
    {
        self.deliver_scan(p, cpu, q.bus(), true, kicks)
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
        let (out, _trace) = self.deliver_scan(
            p,
            cpu,
            Route::Bus { dest, logical, pend: Pend::Nmi },
            false,
            kicks,
        );
        (out, Ghost(_trace@.visits))
    }

    /// Pulse the physical pin named by the full initial APIC ID, even off the APIC bus.
    pub fn deliver_pin<K: Kick>(&self, p: u64, cpu: u64, dest: u64, pin: Pin, kicks: &K) -> (r: (
        Outcome,
        Ghost<Seq<Visit>>,
    ))
        requires
            self.wf(),
            p < self.len(),
            cpu < self.cpus(),
        ensures
            r.1@.len() == MAX_VPS,
            self.scan(p, Route::Pin { dest, pin }, r.1@, r.0),
    {
        let (out, _trace) = self.deliver_scan(p, cpu, Route::Pin { dest, pin }, false, kicks);
        (out, Ghost(_trace@.visits))
    }

    fn receive(&self, p: u64, i: u64, q: Route) -> (r: (Receipt<Received>, Ghost<Visit>))
        requires
            self.wf(),
            p < self.len(),
            i < MAX_VPS,
            q.valid(false),
        ensures
            self.route_visit(p, q, i as int, r.1@),
            r.1@.result == at_receiver(r.0),
            r.0 matches Receipt::Taken(d) ==> d.runner matches Some(cpu) ==> cpu < self.cpus(),
    {
        let slot = self.slot(p, i);
        let vp = Ghost(VpRef { partition: p as nat, index: i as nat });
        let (r, _entries, _pin) = match q {
            Route::Bus { dest, logical, pend } => {
                let (r, entries) = slot.deliver_to(vp, dest, logical, pend);
                (r, entries, Ghost(None))
            },
            Route::Pin { dest, pin } => {
                let (lock, history) = slot.local();
                proof {
                    assert(vp@ == lock.pred().vp);
                }
                let (r, entries, actual) = crate::apic::pin::pulse_at(lock, history, dest, pin);
                (slot.with_runner(r), entries, actual)
            },
        };
        let ghost v = Visit { entries: _entries@, result: at_receiver(r), pin: _pin@ };
        (r, Ghost(v))
    }

    /// The caller keeps the finalized child's membership fixed. Each receiver matches and
    /// delivers under its own lock; only a taken receipt can kick a remote runner after release.
    fn deliver_scan<K: Kick>(&self, p: u64, cpu: u64, q: Route, lowest: bool, kicks: &K) -> (r: (
        Outcome,
        Ghost<Trace>,
    ))
        requires
            self.wf(),
            p < self.len(),
            cpu < self.cpus(),
            q.valid(lowest),
        ensures
            if lowest {
                spec::arbitrated(r.1@)
            } else {
                r.1@.visits.len() == MAX_VPS
            },
            self.scan(p, q, r.1@.visits, r.0),
    {
        let mut out = Outcome { wake: empty_wake(), empty_destination: true };
        let ghost mut visits = Seq::<Visit>::empty();
        let ghost mut fallback: Option<nat> = None;
        let mut i: u64 = 0;
        while i < MAX_VPS
            invariant
                self.wf(),
                p < self.len(),
                cpu < self.cpus(),
                q.valid(lowest),
                i <= MAX_VPS,
                visits.len() == i,
                self.scan(p, q, visits, out),
                lowest ==> spec::fallback(visits, fallback),
            decreases MAX_VPS - i,
        {
            let (r, Ghost(visit)) = self.receive(p, i, q);
            let ghost before = out;
            if !matches!(r, Receipt::NotNamed) {
                out.empty_destination = false;
            }
            if r.wakes() {
                mark_wake(&mut out.wake, i);
            }
            proof {
                proofs::lemma_visit(self, p, q, visits, visit, before, out);
                if lowest {
                    proofs::lemma_candidate(visits, fallback, visit);
                    if fallback is None && visit.result is Dropped {
                        fallback = Some(i as nat);
                    }
                }
                visits = visits.push(visit);
            }
            if let Receipt::Taken(d) = r {
                match d.runner {
                    Some(other) if other != cpu => kicks.kick(other as usize),
                    _ => {},
                }
                if lowest {
                    return (out, Ghost(Trace { visits, receiver: Some(i as nat) }));
                }
            }
            i += 1;
        }
        if out.empty_destination {
            self.entries[p as usize].empty_destinations.add(1);
        }
        (out, Ghost(Trace { visits, receiver: fallback }))
    }
}

} // verus!
