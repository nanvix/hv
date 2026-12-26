// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::register::register_name as name;
use hv_partition::ports::spec::stage_b;
use hv_partition::ports::vps::Vps;
use hv_spec::abi::apic::vlapic_names;
use hv_spec::abi::reg_value;
use hv_spec::prim::{RegId, VpRef};
use hv_spec::state::{Event, Phase, Vp};
use hv_virt::block::ControlBlock;
use vstd::prelude::*;

use super::spec::{kept, refreshed_views, woke};
use super::{Held, Scan};
use crate::apic::history::{LocalView, grown, keeps, marks};
use crate::apic::regs::fold::{lemma_side_class, lemma_side_regs};
use crate::apic::regs::spec::{cached, side_name, tpr_class};
use crate::apic::{from_child, lemma_sourced_events, sourced};
use crate::directory::interrupt::{Outcome, Route};
use crate::directory::ipi::spec::{bits, reported};
use crate::directory::slot::addressed::spec::at;
use crate::directory::slot::scan::spec::{formed, held, sourced_entries};
use crate::directory::spec::key;
use crate::directory::{MAX_VPS, Records};
use crate::record::Record;
use crate::vps::proofs::{lemma_key, lemma_key_range};
use crate::vps::regs::spec::lemma_agrees_names;
use crate::vps::spec::sealed;
use crate::vps::{Blocks, Children};

verus! {

/// The view `v` of a VP of partition `p` with APIC side `side` overlaid (`at`): it's stage B, it holds
/// exactly the side's pending events, and the side's IA32_TSC_DEADLINE and CR8 (`cached`), and it
/// keeps every other register of `v`. Restates `vps::addressed`'s `lemma_view`, which is private
/// there.
pub(in crate::vps) proof fn lemma_at(v: Vp, side: LocalView, p: nat)
    requires
        forall|e: Event| #[trigger] v.events.contains(e) ==> from_child(e, p),
        sourced(side.events, p),
    ensures
        ({
            let x = at(v, side);
            &&& stage_b(x)
            &&& x.events == side.events
            &&& forall|e: Event| #[trigger] x.events.contains(e) ==> from_child(e, p)
            &&& reg_value(x.regs, name::TSC_DEADLINE.0 as nat) == cached(side).0 as int
            &&& tpr_class(x.regs) == cached(side).1 as int
            &&& x.regs.remove_keys(vlapic_names()) == v.regs.remove_keys(vlapic_names())
            &&& forall|id: RegId|
                #![trigger x.regs.contains_key(id)]
                #![trigger v.regs.contains_key(id)]
                !side_name(id) ==> x.regs.contains_key(id) == v.regs.contains_key(id) && (
                v.regs.contains_key(id) ==> x.regs[id] == v.regs[id])
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    lemma_side_regs(v.regs, side);
    lemma_side_class(v.regs, side);
    lemma_sourced_events(side.events, p);
    assert(v.events.filter(|e: Event| e.source is Pic) =~= Set::<Event>::empty());
    assert(at(v, side).events =~= side.events);
    assert(at(v, side).regs.remove_keys(vlapic_names()) =~= v.regs.remove_keys(vlapic_names()));
}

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

    /// Before its first hold, a scan has refreshed nothing.
    pub(super) proof fn lemma_unrefreshed(before: Self, p: nat, t: Scan)
        requires
            before.wf(),
            t.holds == Map::<nat, Held>::empty(),
        ensures
            before.refreshing(before, p, t),
    {
        assert(refreshed_views(before.vps_of(p), t) =~= before.vps_of(p));
    }

    /// A scan below VP `i` hasn't held it, so the port `cur` keeps its entry as the scan found it.
    pub(super) proof fn lemma_unheld(before: Self, cur: Self, p: nat, i: nat, t: Scan)
        requires
            i < MAX_VPS,
            cur.refreshing(before, p, t),
            t.holds.dom() == before.vps_of(p).dom().filter(|j: nat| j < i),
        ensures
            !t.holds.contains_key(i),
            cur.entries@.len() == before.entries@.len(),
            cur.entries@[key(p, i) as int] == before.entries@[key(p, i) as int],
    {
        assert(!t.holds.dom().contains(i));
    }

    /// The hold of VP `i`, `h`, left the side `a`, from which it refreshed the VP's view and its
    /// entry's mark, deadline and CR8, as `receive_addressed` does: the port `after` is `mid` but
    /// for them. So the port stays well formed, and the scan's refreshing extends to the hold. A VP
    /// that the port parked shut has a sealed side, which kept the mark (`keeps`), which isn't
    /// halted, and a hold keeps the side's activity (`grown`), so the new mark isn't halted either.
    pub(super) proof fn lemma_refresh(
        before: Self,
        mid: Self,
        after: Self,
        p: nat,
        i: nat,
        t: Scan,
        h: Held,
    )
        requires
            before.wf(),
            before.held is None,
            before.phase(p) == Some(Phase::Finalized),
            before.vps_of(p).contains_key(i),
            stage_b(before.vps_of(p)[i]),
            i < MAX_VPS,
            t.holds.dom() == before.vps_of(p).dom().filter(|j: nat| j < i),
            mid.wf(),
            mid.refreshing(before, p, t),
            sourced_entries(h.entries, p),
            h.entries.0.value() matches Some(b) && !(b.activity is Shutdown),
            grown(h.entries.0.value(), h.entries.1.value()),
            (before.entry(p, i).seal@ matches Some(s) && s.value()) ==> keeps(
                before.entry(p, i).mark@.value(),
                h.entries.0.value()->Some_0,
            ),
            after.directory == mid.directory,
            after.phases@ == mid.phases@,
            after.offsets@ == mid.offsets@,
            after.pages@ == mid.pages@,
            after.keeps@ == mid.keeps@,
            after.tops@ == mid.tops@,
            after.ptop == mid.ptop,
            after.held == mid.held,
            after.owners@ == mid.owners@,
            after.msrs@ == mid.msrs@,
            after.enterable@ == mid.enterable@,
            after.writers == mid.writers,
            after.starts == mid.starts,
            after.entries@.len() == mid.entries@.len(),
            forall|k: int| k != key(p, i) ==> #[trigger] after.entries@[k] == mid.entries@[k],
            after.entries@[key(p, i) as int] is Some,
            kept(after.entry(p, i), mid.entry(p, i)),
            ({
                let (e, a) = (after.entry(p, i), h.entries.1.value()->Some_0);
                &&& e.mark@.instance_id() == mid.entry(p, i).mark@.instance_id()
                &&& e.mark@.value() == marks(a)
                &&& e.deadline == cached(a).0 && e.cr8 == cached(a).1
                &&& after.vps@ == mid.vps@.insert(
                    p,
                    mid.vps_of(p).insert(i, at(before.vps_of(p)[i], a)),
                )
            }),
        ensures
            after.wf(),
            after.refreshing(before, p, Scan { holds: t.holds.insert(i, h), ..t }),
    {
        let prior = before.vps_of(p)[i];
        let (b, a) = (h.entries.0.value()->Some_0, h.entries.1.value()->Some_0);
        let post = at(prior, a);
        let next = Scan { holds: t.holds.insert(i, h), ..t };
        reveal(sealed);
        assert(!t.holds.dom().contains(i));
        assert(mid.entries@[key(p, i) as int] == before.entries@[key(p, i) as int]);
        assert(mid.vps_of(p)[i] == prior);
        assert(before.part_wf(p));
        assert(before.present(p, i));
        assert(before.entry_wf(p, i));
        assert(mid.present(p, i));
        lemma_at(prior, a, p);
        let e = after.entry(p, i);
        if let Some(tok) = e.token@ {
            if !e.stale {
                lemma_agrees_names(prior, post, e.limits.features, tok.value().1);
            }
        }
        Self::lemma_held_frame(mid, after);
        assert(after.entry_wf(p, i));
        Self::lemma_entry_changed(mid, after, p, i, post);
        Self::lemma_keeps_writers_kept(mid, after);
        assert forall|q: nat, j: nat|
            j < MAX_VPS && !(q == p && next.holds.contains_key(
                j,
            )) implies #[trigger] after.entries@[key(q, j) as int] == before.entries@[key(
            q,
            j,
        ) as int] by {
            if key(q, j) == key(p, i) {
                lemma_key(q, j, p, i);
            }
        }
        assert forall|j: nat| #[trigger] next.holds.contains_key(j) implies after.entries@[key(
            p,
            j,
        ) as int] is Some && kept(after.entry(p, j), before.entry(p, j)) by {
            if j != i {
                assert(t.holds.dom().contains(j));
                if key(p, j) == key(p, i) {
                    lemma_key(p, j, p, i);
                }
            }
        }
        assert(after.vps_of(p) =~= refreshed_views(before.vps_of(p), next));
        assert forall|q: nat| q != p implies #[trigger] after.vps_of(q) == before.vps_of(q) by {
            assert(mid.vps_of(q) == before.vps_of(q));
        }
    }
}

} // verus!
