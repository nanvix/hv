// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP port's scan of a finalized child's VPs for the VMM's destination-based interrupt
//! (AssertVirtualInterrupt, 0303h): it visits the port's own VPs of the child, in ascending index,
//! and holds each one once in its slot (`Slot::assert_at`), with the VP's mark and seal of the
//! side. So the scan's holds are exactly the child's VPs, as hv-spec's finalized call's are
//! (`hypercall::interrupt::scan::spec::Request::complete`), and the hold of a VP that the port
//! parked shut shows that its side kept the mark. Each hold then refreshes the VP's view, mark,
//! deadline and CR8 from the side that it left, as the VP-addressed call does.

use vstd::pervasive::unreached;
use vstd::prelude::*;

use hv_partition::ports::interrupt::{Kind, Request};
#[cfg(verus_only)]
use hv_partition::ports::spec::stage_b;
#[cfg(verus_only)]
use hv_partition::ports::vps::Vps;
#[cfg(verus_only)]
use hv_spec::hypercall::interrupt::input_valid;
#[cfg(verus_only)]
use hv_spec::prim::VpRef;
#[cfg(verus_only)]
use hv_spec::state::Phase::Finalized;
use hv_virt::block::ControlBlock;
use hv_vlapic::local::{Pin, PinReceipt};

use super::{Blocks, Children, Record, Records, key};
use crate::apic::send::{Entries, Pend, Receipt};
use crate::directory::interrupt::{Outcome, Route};
use crate::directory::ipi::{empty_wake, mark_wake};
use crate::directory::slot::Received;
#[cfg(verus_only)]
use crate::directory::slot::addressed::spec::at;
#[cfg(verus_only)]
use crate::directory::slot::scan::spec::routed;

#[cfg(verus_keep_ghost)]
pub mod account;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// The route of valid request `q`: a fixed vector, which it narrows, or an NMI, on the APIC bus, or
/// a pulse of the pin that it names.
pub(crate) fn route(q: Request) -> (r: Route)
    requires
        input_valid(q@.kind, q.logical, q.vector as nat),
    ensures
        r == Route::of(q),
        routed(r),
{
    match q.kind {
        Kind::Fixed | Kind::LowestPriority => Route::Bus {
            dest: q.dest,
            logical: q.logical,
            pend: Pend::Fixed { vector: q.vector as u8, level: q.level },
        },
        Kind::Nmi => Route::Bus { dest: q.dest, logical: q.logical, pend: Pend::Nmi },
        Kind::Lint0 => Route::Pin { dest: q.dest, pin: Pin::Lint0 },
        Kind::Lint1 => Route::Pin { dest: q.dest, pin: Pin::Lint1 },
    }
}

/// One VP's hold in a scan: its position among the scan's holds (`at`), the receipt that it gave,
/// with the runner to kick, the entries of the side's history at its start and end, and a pulse's
/// actual pin result.
pub ghost struct Held {
    pub at: nat,
    pub receipt: Receipt<Received>,
    pub entries: Entries,
    pub pin: Option<PinReceipt>,
}

/// A scan of a finalized child's VPs: its holds, by VP index, the VP indices in the order of the
/// holds, and, for lowest priority, the VP whose taken receipt stopped the scan, if any.
pub ghost struct Scan {
    pub holds: Map<nat, Held>,
    pub order: Seq<nat>,
    pub stop: Option<nat>,
}

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    /// Scans finalized partition `p`'s VPs, all stage B, along `route`, for CPU `cpu`: holds each
    /// VP once, in ascending index, and, for lowest priority (`lowest`), stops at the first that
    /// takes the interrupt. A taken receipt wakes a halted VP, and kicks a runner other than `cpu`,
    /// after the hold. A scan that no VP's destination named counts an empty destination, once. The
    /// slot of a finalized stage B VP holds its side, so one that holds none contradicts the port,
    /// as in `receive_addressed`. Each hold refreshes its VP's view, and its entry's mark, deadline
    /// and CR8, from the side that it left, as `receive_addressed` does, so the views show what the
    /// scan delivered (`refreshing`). The lock holder holds no VP, so no hold is of the VP that it
    /// holds.
    pub fn scan_members(&mut self, p: u16, cpu: u64, route: Route, lowest: bool) -> (r: (
        Outcome,
        Ghost<Scan>,
    ))
        requires
            old(self).wf(),
            old(self).held() is None,
            old(self).phase(p as nat) == Some(Finalized),
            forall|i: nat| #[trigger]
                old(self).vps(p as nat).contains_key(i) ==> stage_b(old(self).vps(p as nat)[i]),
            routed(route),
        ensures
            final(self).wf(),
            old(self).scanned(p as nat, route, lowest, r.1@, r.0),
            final(self).refreshing(*old(self), p as nat, r.1@),
    {
        let ghost before = *self;
        let ghost mut t = Scan { holds: Map::empty(), order: Seq::empty(), stop: None };
        let mut out = Outcome { wake: empty_wake(), empty_destination: true };
        let end = self.top(p);
        proof {
            assert(before.vps(p as nat) == before.vps_of(p as nat));
            before.lemma_start(p as nat, route, lowest, t, out);
            Self::lemma_unrefreshed(before, p as nat, t);
        }
        let mut i: u32 = 0;
        while i < end
            invariant
                before == *old(self),
                before.wf(),
                before.held() is None,
                before.phase(p as nat) == Some(Finalized),
                forall|j: nat| #[trigger]
                    before.vps_of(p as nat).contains_key(j) ==> stage_b(before.vps_of(p as nat)[j]),
                routed(route),
                i <= end,
                before.bounded(p as nat, end as nat),
                before.scanning(p as nat, route, lowest, i as nat, t, out),
                self.wf(),
                self.refreshing(before, p as nat, t),
            decreases end - i,
        {
            proof {
                before.lemma_slot(p as nat, i as nat, end as nat);
                Self::lemma_unheld(before, *self, p as nat, i as nat, t);
            }
            let k = key(p, i);
            if self.entries[k].is_some() {
                let ghost mid = *self;
                let e = self.entries[k].as_mut().unwrap();
                let (r, cached, Tracked(entries), Ghost(pin)) = e.slot.assert_at(
                    Ghost(VpRef { partition: p as nat, index: i as nat }),
                    route,
                    Tracked(e.mark.borrow_mut()),
                    Tracked(e.seal.borrow()),
                );
                let (r, cached) = match (r, cached) {
                    (Some(r), Some(cached)) => (r, cached),
                    _ => {
                        M::stop();
                        unreached()
                    },
                };
                e.deadline = cached.0;
                e.cr8 = cached.1;
                let ghost prior = before.vps_of(p as nat)[i as nat];
                self.vps = Ghost(
                    mid.vps@.insert(
                        p as nat,
                        mid.vps_of(p as nat).insert(i as nat, at(prior, entries.1.value()->Some_0)),
                    ),
                );
                let ghost prev = out;
                if !matches!(r, Receipt::NotNamed) {
                    out.empty_destination = false;
                }
                if r.wakes() {
                    mark_wake(&mut out.wake, i as u64);
                }
                let ghost h = Held { at: t.order.len(), receipt: r, entries, pin };
                proof {
                    before.lemma_hold(p as nat, route, lowest, i as nat, t, prev, h, out);
                    Self::lemma_refresh(before, mid, *self, p as nat, i as nat, t, h);
                    t =
                    Scan { holds: t.holds.insert(i as nat, h), order: t.order.push(i as nat), ..t };
                }
                if let Receipt::Taken(d) = r {
                    match d.runner {
                        Some(other) if other != cpu => M::kick_runner(other as usize),
                        _ => {},
                    }
                    if lowest {
                        let ghost s = Scan { stop: Some(i as nat), ..t };
                        proof {
                            assert(self.refreshing(before, p as nat, s));
                        }
                        return (out, Ghost(s));
                    }
                }
            } else {
                proof {
                    before.lemma_skip(p as nat, route, lowest, i as nat, t, out);
                }
            }
            i += 1;
        }
        if out.empty_destination {
            self.directory.count_empty_destination(p as u64);
        }
        proof {
            before.lemma_end(p as nat, route, lowest, end as nat, t, out);
        }
        (out, Ghost(t))
    }

    /// Partition `p`'s VP high-water mark: its VPs' indices are below it.
    fn top(&self, p: u16) -> (end: u32)
        requires
            self.wf(),
            self.phase(p as nat) is Some,
        ensures
            self.bounded(p as nat, end as nat),
    {
        proof {
            self.lemma_top(p as nat);
        }
        self.tops[p as usize]
    }
}

} // verus!
