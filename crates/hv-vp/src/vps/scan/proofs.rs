// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_partition::ports::vps::Vps;
use hv_spec::prim::VpRef;
use hv_virt::block::ControlBlock;
use vstd::prelude::*;

use super::spec::woke;
use super::{Held, Scan};
use crate::apic::history::keeps;
use crate::directory::interrupt::{Outcome, Route};
use crate::directory::ipi::spec::{bits, reported};
use crate::directory::slot::scan::spec::{formed, held, sourced_entries};
use crate::directory::spec::key;
use crate::directory::{MAX_VPS, Records};
use crate::record::Record;
use crate::vps::proofs::lemma_key_range;
use crate::vps::spec::sealed;
use crate::vps::{Blocks, Children};

verus! {

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    /// Partition `p`'s VPs' indices are below its high-water mark.
    pub(super) proof fn lemma_top(&self, p: nat)
        requires
            self.wf(),
            self.phase(p) is Some,
        ensures
            p < self.tops@.len(),
            self.bounded(p, self.tops@[p as int] as nat),
    {
        assert(self.bounds_wf());
        assert(self.part_wf(p));
        assert forall|i: nat| #[trigger] self.vps_of(p).contains_key(i) implies i
            < self.tops@[p as int] by {
            assert(self.present(p, i));
        }
    }

    /// The scan starts with no hold, an empty destination, and no wake.
    pub(super) proof fn lemma_start(
        &self,
        p: nat,
        route: Route,
        lowest: bool,
        t: Scan,
        out: Outcome,
    )
        requires
            t == (Scan { holds: Map::empty(), order: Seq::empty(), stop: None }),
            out.empty_destination,
            bits(out.wake) == reported(None),
        ensures
            self.scanning(p, route, lowest, 0, t, out),
    {
        assert(t.holds.dom() =~= self.vps_of(p).dom().filter(|j: nat| j < 0));
    }

    /// Slot `i` of partition `p`, below the bound of the partition's VPs, holds an entry exactly if
    /// VP `i` exists, with the VP's slot, mark and seal, as `Slot::assert_at` takes them.
    pub(super) proof fn lemma_slot(&self, p: nat, i: nat, end: nat)
        requires
            self.wf(),
            self.phase(p) is Some,
            i < end,
            self.bounded(p, end),
        ensures
            key(p, i) < self.entries@.len(),
            (self.entries@[key(p, i) as int] is Some) == self.vps_of(p).contains_key(i),
            self.entries@[key(p, i) as int] is Some ==> {
                let e = self.entry(p, i);
                &&& e.slot.key() == key(p, i)
                &&& e.mark@.instance_id() == e.slot.apic_id()
                &&& e.seal@ matches Some(s) ==> s.instance_id() == e.slot.apic_id()
            },
    {
        assert(self.part_wf(p));
        lemma_key_range(p, i, self.phases@.len());
        if self.entries@[key(p, i) as int] is Some {
            assert(self.present(p, i));
            assert(self.entry_wf(p, i));
        }
    }

    /// A VP that doesn't exist takes no hold.
    pub(super) proof fn lemma_skip(
        &self,
        p: nat,
        route: Route,
        lowest: bool,
        i: nat,
        t: Scan,
        out: Outcome,
    )
        requires
            self.scanning(p, route, lowest, i, t, out),
            !self.vps_of(p).contains_key(i),
        ensures
            self.scanning(p, route, lowest, i + 1, t, out),
    {
        assert(t.holds.dom() =~= self.vps_of(p).dom().filter(|j: nat| j < i + 1));
    }

    /// The hold of VP `i`, `h`, as `Slot::assert_at` gave it, extends the scan and its outcome,
    /// and ends a lowest-priority scan if it took the interrupt.
    pub(super) proof fn lemma_hold(
        &self,
        p: nat,
        route: Route,
        lowest: bool,
        i: nat,
        t: Scan,
        before: Outcome,
        h: Held,
        after: Outcome,
    )
        requires
            i < MAX_VPS,
            self.vps_of(p).contains_key(i),
            self.scanning(p, route, lowest, i, t, before),
            h.at == t.order.len(),
            held(
                self.entry(p, i).slot.apic_id(),
                VpRef { partition: p, index: i },
                route,
                Some(h.receipt),
                h.entries,
                h.pin,
            ),
            sourced_entries(h.entries, p),
            formed(h.entries),
            (self.entry(p, i).seal@ matches Some(s) && s.value()) ==> (
            h.entries.0.value() matches Some(b) && keeps(self.entry(p, i).mark@.value(), b)),
            after.empty_destination == (before.empty_destination && h.receipt is NotNamed),
            bits(after.wake) == if woke(h.receipt) {
                bits(before.wake).update(i as int, true)
            } else {
                bits(before.wake)
            },
        ensures
            ({
                let next = Scan { holds: t.holds.insert(i, h), order: t.order.push(i), ..t };
                &&& !(lowest && h.receipt is Taken) ==> self.scanning(
                    p,
                    route,
                    lowest,
                    i + 1,
                    next,
                    after,
                )
                &&& lowest && h.receipt is Taken ==> self.scanned(
                    p,
                    route,
                    lowest,
                    Scan { stop: Some(i), ..next },
                    after,
                )
            }),
    {
        let members = self.vps_of(p).dom();
        let next = Scan { holds: t.holds.insert(i, h), order: t.order.push(i), ..t };
        reveal(sealed);
        assert(self.member_held(p, route, i, h));
        assert(next.holds.dom() =~= members.filter(|j: nat| j < i + 1));
        assert(next.holds.dom() =~= members.filter(|j: nat| j <= i));
        assert forall|k: int|
            #![trigger next.order[k]]
            0 <= k < next.order.len() implies next.holds.contains_key(next.order[k])
            && next.holds[next.order[k]].at == k by {
            if k < t.order.len() {
                assert(next.order[k] == t.order[k]);
                assert(t.holds.contains_key(t.order[k]));
            }
        }
        assert forall|j: nat| #[trigger] next.holds.contains_key(j) implies next.holds[j].at
            < next.order.len() && next.order[next.holds[j].at as int] == j by {
            if j != i {
                assert(t.holds.contains_key(j));
            }
        }
        assert forall|a: int, b: int| 0 <= a < b < next.order.len() implies #[trigger] next.order[a]
            < #[trigger] next.order[b] by {
            assert(t.holds.contains_key(t.order[a]));
            if b < t.order.len() {
                assert(t.order[a] < t.order[b]);
            }
        }
        assert forall|j: nat| #[trigger] next.holds.contains_key(j) implies self.member_held(
            p,
            route,
            j,
            next.holds[j],
        ) by {
            if j != i {
                assert(t.holds.contains_key(j));
            }
        }
        if after.empty_destination {
            assert forall|j: nat| #[trigger]
                next.holds.contains_key(j) implies next.holds[j].receipt is NotNamed by {
                if j != i {
                    assert(t.holds.contains_key(j));
                }
            }
        } else if h.receipt is NotNamed {
            let j = choose|j: nat| #[trigger]
                t.holds.contains_key(j) && !(t.holds[j].receipt is NotNamed);
            assert(next.holds.contains_key(j));
        } else {
            assert(next.holds.contains_key(i));
        }
        assert forall|j: int| 0 <= j < MAX_VPS implies #[trigger] bits(after.wake)[j] == (
        next.holds.contains_key(j as nat) && woke(next.holds[j as nat].receipt)) by {
            if j != i {
                assert(next.holds.contains_key(j as nat) == t.holds.contains_key(j as nat));
            }
        }
        assert(self.holding(p, route, next, after));
        if lowest {
            assert forall|j: nat| #[trigger] next.holds.contains_key(j) && j != i implies !(
            next.holds[j].receipt is Taken) by {
                assert(t.holds.contains_key(j));
            }
        }
    }

    /// A scan that went past every VP of the partition held them all.
    pub(super) proof fn lemma_end(
        &self,
        p: nat,
        route: Route,
        lowest: bool,
        end: nat,
        t: Scan,
        out: Outcome,
    )
        requires
            self.scanning(p, route, lowest, end, t, out),
            self.bounded(p, end),
        ensures
            self.scanned(p, route, lowest, t, out),
    {
        assert(t.holds.dom() =~= self.vps_of(p).dom());
    }
}

} // verus!
