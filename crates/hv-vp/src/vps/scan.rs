// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP port's scan of a finalized child's VPs for the VMM's destination-based interrupt
//! (AssertVirtualInterrupt, 0303h): it visits the port's own VPs of the child, in ascending index,
//! and holds each one once in its slot (`Slot::assert_at`), with the VP's mark and seal of the
//! side. So the scan's holds are exactly the child's VPs, as hv-spec's finalized call's are
//! (`hypercall::interrupt::scan::spec::Request::complete`), and the hold of a VP that the port
//! parked shut shows that its side kept the mark.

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
    /// as in `receive_addressed`.
    pub fn scan_members(&self, p: u16, cpu: u64, route: Route, lowest: bool) -> (r: (
        Outcome,
        Ghost<Scan>,
    ))
        requires
            self.wf(),
            self.phase(p as nat) == Some(Finalized),
            forall|i: nat| #[trigger]
                self.vps(p as nat).contains_key(i) ==> stage_b(self.vps(p as nat)[i]),
            routed(route),
        ensures
            self.scanned(p as nat, route, lowest, r.1@, r.0),
    {
        let ghost mut t = Scan { holds: Map::empty(), order: Seq::empty(), stop: None };
        let mut out = Outcome { wake: empty_wake(), empty_destination: true };
        let end = self.top(p);
        proof {
            self.lemma_start(p as nat, route, lowest, t, out);
        }
        let mut i: u32 = 0;
        while i < end
            invariant
                self.wf(),
                self.phase(p as nat) == Some(Finalized),
                routed(route),
                i <= end,
                self.bounded(p as nat, end as nat),
                self.scanning(p as nat, route, lowest, i as nat, t, out),
            decreases end - i,
        {
            proof {
                self.lemma_slot(p as nat, i as nat, end as nat);
            }
            if let Some(e) = &self.entries[key(p, i)] {
                let (r, Tracked(entries), Ghost(pin)) = e.slot.assert_at(
                    Ghost(VpRef { partition: p as nat, index: i as nat }),
                    route,
                    Tracked(e.mark.borrow()),
                    Tracked(e.seal.borrow()),
                );
                let r = match r {
                    Some(r) => r,
                    None => {
                        M::stop();
                        unreached()
                    },
                };
                let ghost before = out;
                if !matches!(r, Receipt::NotNamed) {
                    out.empty_destination = false;
                }
                if r.wakes() {
                    mark_wake(&mut out.wake, i as u64);
                }
                let ghost h = Held { at: t.order.len(), receipt: r, entries, pin };
                proof {
                    self.lemma_hold(p as nat, route, lowest, i as nat, t, before, h, out);
                    t =
                    Scan { holds: t.holds.insert(i as nat, h), order: t.order.push(i as nat), ..t };
                }
                if let Receipt::Taken(d) = r {
                    match d.runner {
                        Some(other) if other != cpu => M::kick_runner(other as usize),
                        _ => {},
                    }
                    if lowest {
                        return (out, Ghost(Scan { stop: Some(i as nat), ..t }));
                    }
                }
            } else {
                proof {
                    self.lemma_skip(p as nat, route, lowest, i as nat, t, out);
                }
            }
            i += 1;
        }
        if out.empty_destination {
            self.directory.count_empty_destination(p as u64);
        }
        proof {
            self.lemma_end(p as nat, route, lowest, end as nat, t, out);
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
