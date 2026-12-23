// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_partition::ports::interrupt::Request;
use hv_partition::ports::vps::Vps;
use hv_spec::prim::VpRef;
use hv_spec::state::Vp;
use hv_virt::block::ControlBlock;
use vstd::prelude::*;

use super::{Held, Scan};
use crate::apic::history::keeps;
use crate::apic::send::Receipt;
use crate::directory::interrupt::{Outcome, Route};
use crate::directory::ipi::spec::bits;
use crate::directory::slot::Received;
use crate::directory::slot::addressed::spec::at;
use crate::directory::slot::scan::spec::{formed, held, sourced_entries};
use crate::directory::spec::key;
use crate::directory::{MAX_VPS, Records};
use crate::record::Record;
use crate::vps::spec::sealed;
use crate::vps::{Blocks, Children, Entry};

verus! {

/// Entry `e` is `before` but for its mark, deadline and CR8, which a hold of its VP's side refreshes.
pub(in crate::vps) open spec fn kept<
    B: ControlBlock + 'static,
    M: Records<Record<B>> + Blocks<B> + 'static,
>(e: Entry<B, M>, before: Entry<B, M>) -> bool {
    &&& e.slot == before.slot
    &&& e.frames == before.frames
    &&& e.run_page == before.run_page
    &&& e.limits == before.limits
    &&& e.apic == before.apic
    &&& e.claim == before.claim
    &&& e.shut == before.shut
    &&& e.stale == before.stale
    &&& e.token == before.token
    &&& e.seal == before.seal
    &&& e.words == before.words
}

/// Receipt `r` names a VP that was halted as it took the interrupt: one that the VMM's call wakes.
pub open spec fn woke(r: Receipt<Received>) -> bool {
    r matches Receipt::Taken(d) && d.activity is Halted
}

/// Views `vps` once scan `t` refreshed those of the VPs that it held from the sides that their
/// holds left (`directory::slot::addressed::spec::at`), as `receive_addressed` refreshes a view.
pub open spec fn refreshed_views(vps: Map<nat, Vp>, t: Scan) -> Map<nat, Vp> {
    Map::new(
        vps.dom(),
        |j: nat|
            if t.holds.contains_key(j) {
                at(vps[j], t.holds[j].entries.1.value()->Some_0)
            } else {
                vps[j]
            },
    )
}

impl Scan {
    /// The scan's holds are its order's, each at its position in it, and its order ascends.
    pub open spec fn ordered(self) -> bool {
        &&& forall|k: int|
            #![trigger self.order[k]]
            0 <= k < self.order.len() ==> self.holds.contains_key(self.order[k])
                && self.holds[self.order[k]].at == k
        &&& forall|i: nat| #[trigger]
            self.holds.contains_key(i) ==> self.holds[i].at < self.order.len()
                && self.order[self.holds[i].at as int] == i
        &&& forall|a: int, b: int|
            0 <= a < b < self.order.len() ==> #[trigger] self.order[a] < #[trigger] self.order[b]
    }
}

/// What the holds `holds` give the call's outcome `out`: an empty destination exactly if no hold
/// was named, and the wake bit of each VP that a hold found halted as it took the interrupt.
pub open spec fn accounted(holds: Map<nat, Held>, out: Outcome) -> bool {
    &&& out.empty_destination == forall|i: nat| #[trigger]
        holds.contains_key(i) ==> holds[i].receipt is NotNamed
    &&& forall|i: int|
        0 <= i < MAX_VPS ==> #[trigger] bits(out.wake)[i] == (holds.contains_key(i as nat) && woke(
            holds[i as nat].receipt,
        ))
}

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    /// Partition `p`'s VPs' indices are below `end`, which is at most `MAX_VPS`.
    pub open(super) spec fn bounded(&self, p: nat, end: nat) -> bool {
        &&& end <= MAX_VPS
        &&& forall|i: nat| #[trigger] self.vps_of(p).contains_key(i) ==> i < end
    }

    /// What the hold of VP `i` of partition `p` along `route` gave, `h` (`Slot::assert_at`): the
    /// hold of the side whose history the VP's slot keeps, with its events' sources, a side at the
    /// hold's start that any VP reads back once it overlays it (`formed`), and, if the port's seal of
    /// the side is sealed, one that kept the port's mark.
    pub open(super) spec fn member_held(&self, p: nat, route: Route, i: nat, h: Held) -> bool {
        let e = self.entry(p, i);
        &&& held(
            e.slot.apic_id(),
            VpRef { partition: p, index: i },
            route,
            Some(h.receipt),
            h.entries,
            h.pin,
        )
        &&& sourced_entries(h.entries, p)
        &&& formed(h.entries)
        &&& sealed(e.seal@) ==> keeps(e.mark@.value(), h.entries.0.value()->Some_0)
    }

    /// Scan `t`'s holds, in order, and the outcome `out` that they give, along `route`.
    pub open(super) spec fn holding(&self, p: nat, route: Route, t: Scan, out: Outcome) -> bool {
        &&& t.ordered()
        &&& forall|i: nat| #[trigger]
            t.holds.contains_key(i) ==> self.member_held(p, route, i, t.holds[i])
        &&& accounted(t.holds, out)
    }

    /// The scan of partition `p`'s VPs along `route` so far, below index `i`: it held each VP once,
    /// and, for lowest priority (`lowest`), none took the interrupt.
    pub open(super) spec fn scanning(
        &self,
        p: nat,
        route: Route,
        lowest: bool,
        i: nat,
        t: Scan,
        out: Outcome,
    ) -> bool {
        &&& t.stop is None
        &&& t.holds.dom() == self.vps_of(p).dom().filter(|j: nat| j < i)
        &&& lowest ==> forall|j: nat| #[trigger]
            t.holds.contains_key(j) ==> !(t.holds[j].receipt is Taken)
        &&& self.holding(p, route, t, out)
    }

    /// Scan `t` of finalized partition `p`'s VPs along `route`, with outcome `out`: it held each VP
    /// once, in ascending index, but that, for lowest priority (`lowest`), it stopped at the first
    /// VP that took the interrupt (`stop`), if any.
    pub open(super) spec fn scanned(
        &self,
        p: nat,
        route: Route,
        lowest: bool,
        t: Scan,
        out: Outcome,
    ) -> bool {
        let members = self.vps_of(p).dom();
        &&& t.holds.dom() == match t.stop {
            Some(w) => members.filter(|j: nat| j <= w),
            None => members,
        }
        &&& t.stop matches Some(w) ==> lowest && t.holds.contains_key(w)
            && t.holds[w].receipt is Taken
        &&& lowest ==> forall|j: nat| #[trigger]
            t.holds.contains_key(j) && t.stop != Some(j) ==> !(t.holds[j].receipt is Taken)
        &&& self.holding(p, route, t, out)
    }

    /// The port `self` is `before` once a scan of partition `p`'s VPs held those of scan `t`: each
    /// hold refreshed its VP's view from the side that it left (`refreshed_views`), as
    /// `receive_addressed` does, and kept the rest of the VP's entry (`kept`) but its mark, deadline
    /// and CR8. The hold refreshes those three too, but this frame doesn't state them: the port's
    /// invariant (`wf`) ties them to the view where it needs them, for a VP that the lock holder
    /// holds or that the port parked shut with a view that isn't stale (`entry_wf`). The
    /// port changed nothing else that a spec reads. The frame leaves out the TSC rearm's scratch
    /// (`rearm_words`) and the CPUs' paging features (`paging`), which only executable code reads,
    /// and which the scan doesn't change either. Each hold found a side, which is never shut down:
    /// only the VP's record holds a shutdown.
    pub open(in crate::vps) spec fn refreshing(&self, before: Self, p: nat, t: Scan) -> bool {
        &&& self.directory == before.directory
        &&& self.phases@ == before.phases@
        &&& self.offsets@ == before.offsets@
        &&& self.pages@ == before.pages@
        &&& self.keeps@ == before.keeps@
        &&& self.tops@ == before.tops@
        &&& self.ptop == before.ptop
        &&& self.held == before.held
        &&& self.owners@ == before.owners@
        &&& self.msrs@ == before.msrs@
        &&& self.enterable@ == before.enterable@
        &&& self.writers == before.writers
        &&& self.starts == before.starts
        &&& self.entries@.len() == before.entries@.len()
        &&& forall|q: nat, j: nat|
            #![trigger self.entries@[key(q, j) as int]]
            j < MAX_VPS && !(q == p && t.holds.contains_key(j)) ==> self.entries@[key(q, j) as int]
                == before.entries@[key(q, j) as int]
        &&& forall|j: nat| #[trigger]
            t.holds.contains_key(j) ==> {
                &&& self.entries@[key(p, j) as int] is Some
                &&& kept(self.entry(p, j), before.entry(p, j))
                &&& t.holds[j].entries.0.value() matches Some(b) && !(b.activity is Shutdown)
            }
        &&& self.vps_of(p) == refreshed_views(before.vps_of(p), t)
        &&& forall|q: nat| q != p ==> #[trigger] self.vps_of(q) == before.vps_of(q)
    }

    /// Scan `t` of finalized partition `p`'s VPs for valid request `q`, with outcome `out`
    /// (`scanned`, along the request's route).
    pub open(in crate::vps) spec fn scanned_for(
        &self,
        p: u16,
        q: Request,
        t: Scan,
        out: Outcome,
    ) -> bool {
        self.scanned(p as nat, Route::of(q), q.kind is LowestPriority, t, out)
    }
}

} // verus!
