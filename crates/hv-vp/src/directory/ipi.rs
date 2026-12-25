// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Resolving an ICR within its sender's partition and notifying its receivers: of a fixed or
//! lowest-priority interrupt, an NMI, an INIT, or a SIPI.

use hv_abi_verus::vp::WakeSet;
use hv_shootdown::partition::Kick;
#[cfg(verus_only)]
use hv_spec::prim::VpRef;
#[cfg(verus_only)]
use hv_vlapic::ipi::spec::dest_matches;
use hv_vlapic::ipi::{Dest, resolve};
use hv_vlapic::vectors::VectorSet;
use vstd::prelude::*;

use super::{Directory, MAX_VPS, Records};
use crate::apic::Activity;
use crate::apic::history::LocalHistory;
use crate::apic::send::Entries;
use crate::apic::send::{Sender, decode};

#[cfg(verus_keep_ghost)]
pub mod model;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
#[cfg(verus_only)]
use spec::*;

verus! {

pub ghost struct Scan {
    pub slots: Seq<LocalHistory::history>,
    pub addressed: Seq<bool>,
    pub targets: Seq<bool>,
}

pub ghost struct Trace {
    pub scan: Option<Scan>,
    pub receipts: Map<int, Entries>,
}

pub(crate) fn empty_wake() -> (w: WakeSet)
    ensures
        bits(w) == reported(None),
{
    let w = WakeSet([0;32]);
    proof {
        proofs::lemma_empty(w);
    }
    w
}

pub(crate) fn mark_wake(w: &mut WakeSet, i: u64)
    requires
        i < MAX_VPS,
    ensures
        bits(*final(w)) == bits(*old(w)).update(i as int, true),
        bits(*final(w)).contains(true),
{
    let ghost before = *w;
    let k = (i / 8) as usize;
    w.0[k] |= 1u8 << (i % 8);
    proof {
        proofs::lemma_insert(before, *w, i);
    }
}

impl<R, M: Records<R>> Directory<R, M> {
    /// Read each slot under its own lock; the views describe individual observations, not an
    /// atomic partition snapshot. A VP off the APIC bus is not a candidate for arbitration. It
    /// also returns the entry that it observed of the sender's own side, `s`'s.
    fn ipi_targets(&self, p: u64, s: u8, icr: u64, x2apic: bool) -> (r: (
        VectorSet,
        Ghost<Scan>,
        Tracked<LocalHistory::history>,
    ))
        requires
            self.wf(),
            p < self.len(),
        ensures
            self.scanned(p, s, icr, x2apic, r.1@),
            r.0@ == r.1@.targets,
            r.2@.instance_id() == self.history_id(p as nat, s as nat),
    {
        let mut vps: [Option<Dest>; 256] = [None;256];
        let ghost mut slots: Seq<LocalHistory::history> = Seq::empty();
        let tracked mut own: Option<LocalHistory::history> = None;
        let mut i: usize = 0;
        while i < 256
            invariant
                self.wf(),
                p < self.len(),
                i <= 256,
                slots.len() == i,
                forall|t: int|
                    0 <= t < i ==> #[trigger] slots[t].instance_id() == self.history_id(
                        p as nat,
                        t as nat,
                    ),
                forall|t: int| 0 <= t < i ==> (#[trigger] vps@[t] is Some) == on_bus(slots[t]),
                forall|t: int|
                    0 <= t < i && #[trigger] vps@[t] is Some ==> dest_matches(
                        vps@[t].unwrap(),
                        slots[t].value()->Some_0.apic,
                    ),
                (s as int) < i ==> own is Some && own->Some_0.instance_id() == self.history_id(
                    p as nat,
                    s as nat,
                ),
            decreases 256 - i,
        {
            let (lock, _instance) = self.slot(p, i as u64).local();
            let hold = lock.acquire_read();
            let cell = hold.borrow();
            let tracked entry = _instance.borrow().observe(cell.clock.borrow());
            let d = match &cell.local {
                Some(l) if l.vlapic.on_bus() => Some(l.vlapic.registers().dest()),
                _ => None,
            };
            proof {
                slots = slots.push(entry);
                if i == s as usize {
                    own = Some(entry);
                }
            }
            hold.release_read();
            vps[i] = d;
            i += 1;
        }
        let tracked own = own.tracked_unwrap();
        if vps[s as usize].is_none() {
            let empty = VectorSet::empty();
            return (empty, Ghost(Scan { slots, addressed: empty@, targets: empty@ }), Tracked(own));
        }
        let (_addressed, targets) = resolve(&vps, s as usize, icr, x2apic, Ghost(apics(slots)));
        proof {
            hv_vlapic::vectors::proofs::lemma_view_len(targets);
        }
        (targets, Ghost(Scan { slots, addressed: _addressed@, targets: targets@ }), Tracked(own))
    }

    /// Send the completed ICR's fixed interrupt, NMI, INIT or SIPI. Return a run-page bitmap only
    /// for VPs in this partition that received it while halted or waiting for a SIPI, or `None` if
    /// there are no such VPs. Ask `kicks` to interrupt remote runners after releasing the receiver
    /// lock. It also returns the last entry of the sender's own side, `s`'s, that the send's holds
    /// found or wrote: its delivery's, if it names the sender, and otherwise the scan's, or none for
    /// an ICR that names no delivery, which holds no side.
    pub fn send_ipi<K: Kick>(
        &self,
        p: u64,
        s: u8,
        cpu: u64,
        icr: u64,
        x2apic: bool,
        kicks: &K,
    ) -> (r: (Option<WakeSet>, Ghost<Trace>, Tracked<Option<LocalHistory::history>>))
        requires
            self.wf(),
            p < self.len(),
            cpu < self.cpus(),
        ensures
            self.sent(p, s, icr, x2apic, reported(r.0), r.1@),
            r.0 is Some <==> reported(r.0).contains(true),
            r.2@ matches Some(e) ==> e.instance_id() == self.history_id(p as nat, s as nat),
    {
        let mut wake = empty_wake();
        let mut any = false;
        let ghost mut receipts: Map<int, Entries> = Map::empty();
        let Some(pend) = decode(icr, x2apic) else {
            return (None, Ghost(Trace { scan: None, receipts }), Tracked(None));
        };
        let (targets, _scan, Tracked(scanned)) = self.ipi_targets(p, s, icr, x2apic);
        let tracked mut own = scanned;
        let from = Sender::Ipi(Ghost(VpRef { partition: p as nat, index: s as nat }));
        let mut i: u64 = 0;
        while i < MAX_VPS
            invariant
                self.wf(),
                p < self.len(),
                self.scanned(p, s, icr, x2apic, _scan@),
                targets@ == _scan@.targets,
                crate::apic::send::spec::decoded(icr, x2apic) == Some(pend),
                from == Sender::Ipi(Ghost(VpRef { partition: p as nat, index: s as nat })),
                i <= MAX_VPS,
                self.deliveries(p, from, pend, targets@, receipts, i as int, bits(wake)),
                any == bits(wake).contains(true),
                own.instance_id() == self.history_id(p as nat, s as nat),
            decreases MAX_VPS - i,
        {
            if targets.contains(i as u8) {
                let vp = Ghost(VpRef { partition: p as nat, index: i as nat });
                let (d, Tracked(entries)) = self.slot(p, i).deliver(vp, from, pend);
                proof {
                    receipts = receipts.insert(i as int, entries);
                    if i == s as u64 {
                        own = entries.1;
                    }
                }
                if let Some(d) = d {
                    if !matches!(d.activity, Activity::Active) {
                        mark_wake(&mut wake, i);
                        any = true;
                    }
                    match d.runner {
                        Some(other) if other != cpu => kicks.kick(other as usize),
                        _ => {},
                    }
                }
            }
            i += 1;
        }
        let result = if any {
            Some(wake)
        } else {
            None
        };
        proof {
            proofs::lemma_report(wake, result);
        }
        (result, Ghost(Trace { scan: Some(_scan@), receipts }), Tracked(Some(own)))
    }
}

} // verus!
