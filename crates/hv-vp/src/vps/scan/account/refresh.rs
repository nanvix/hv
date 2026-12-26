// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The views that the VP port's finalized scan refreshes, in hv-spec's terms: the view of each VP
//! that the scan held shows the VP that its hold left (`left`) once other CPUs ran, as hv-partition's
//! `ports::interrupt::finalized::refreshed` states it, and as hv-spec's `env::runs_settle` from the
//! call's end needs of a VP that a triple fault shut down (`env::shut_run`).

use hv_partition::ports::interrupt::Request as PortRequest;
use hv_partition::ports::interrupt::finalized::{Scanned, refreshed, settles};
use hv_partition::ports::interrupt::spec::framed;
use hv_partition::ports::spec::stage_b;
use hv_partition::ports::vps::Vps;
use hv_spec::abi::apic::{APIC_IRR0, regs_of, vlapic_names};
use hv_spec::hypercall::interrupt::input_valid;
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, Phase, Vp};
use hv_virt::block::ControlBlock;
use vstd::prelude::*;

use super::{held_request, holds_of, left, seen, take, took_of, visit};
use crate::apic::from_child;
use crate::directory::interrupt::Outcome;
use crate::directory::slot::addressed::spec::at;
use crate::directory::slot::scan::spec::sourced_entries;
use crate::directory::{MAX_VPS, Records};
use crate::record::Record;
use crate::vps::proofs::lemma_from_child;
use crate::vps::scan::proofs::lemma_at;
use crate::vps::scan::spec::woke;
use crate::vps::scan::{Held, Scan};
use crate::vps::{Blocks, Children};

verus! {

/// The VP that hold `h` for `q` of VP `i` of child `p`, whose view is `v`, left (`left`) settles to
/// the view that the hold refreshes from the side `a` that it left (`at`), which is `v` but for its
/// registers and pending events. The hold's step at the VP that it found (`seen`) writes only the
/// vLAPIC's registers, and leaves the side's pending events (`Visit::local_effect`). The side, which
/// is never shut down, gives the VP that the hold found its activity, but that one whose view is
/// shut down stays so, as its refreshed view does.
proof fn lemma_left(v: Vp, p: nat, i: nat, q: PortRequest, h: Held)
    requires
        forall|e: Event| #[trigger] v.events.contains(e) ==> from_child(e, p),
        sourced_entries(h.entries, p),
        h.entries.0.value() matches Some(b) && !(b.activity is Shutdown),
        visit(h).observation(
            seen(v, h.entries.0.value()->Some_0),
            VpRef { partition: p, index: i },
            held_request(q),
            take(q, h),
            woke(h.receipt),
            None,
        ),
    ensures
        h.entries.1.value() is Some,
        ({
            let x = at(v, h.entries.1.value()->Some_0);
            &&& x == Vp { regs: x.regs, events: x.events, ..v }
            &&& settles(left(v, p, i, q, h), x, p)
        }),
{
    let (b, a) = (h.entries.0.value()->Some_0, h.entries.1.value()->Some_0);
    let x = seen(v, b);
    let y = left(v, p, i, q, h);
    let z = at(v, a);
    lemma_at(v, b, p);
    lemma_at(v, a, p);
    assert(y.events =~= z.events);
    if let Some(t) = take(q, h) {
        if t.1 is Fixed {
            // The receipt writes the APIC's names but the IRR's, IA32_APIC_BASE,
            // IA32_TSC_DEADLINE, and the timer's count, all of them the vLAPIC's.
            let w = regs_of(a.apic, false).remove_keys(Set::<nat>::range(APIC_IRR0, APIC_IRR0 + 8));
            assert forall|n: nat| #[trigger] w.contains_key(n) implies vlapic_names().contains(
                n,
            ) by {}
        }
    }
    assert(y.regs.remove_keys(vlapic_names()) =~= x.regs.remove_keys(vlapic_names()));
    lemma_from_child(z.events, p);
}

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    /// The port `after` is `self` once scan `t` of child `p`'s VPs for `q`, with outcome `out`,
    /// refreshed the views of the VPs that it held (`refreshing`): it's well formed, the view of each
    /// VP that the scan held shows, in hv-spec's terms, the VP that its hold left once other CPUs ran
    /// (`finalized::refreshed`), and the port changed nothing else (`framed`).
    pub(in crate::vps) proof fn lemma_refreshed(
        &self,
        after: Self,
        p: u16,
        q: PortRequest,
        t: Scan,
        out: Outcome,
    )
        requires
            self.wf(),
            self.phase(p as nat) == Some(Phase::Finalized),
            input_valid(q@.kind, q.logical, q.vector as nat),
            forall|i: nat| #[trigger]
                self.vps_of(p as nat).contains_key(i) ==> stage_b(self.vps_of(p as nat)[i]),
            self.scanned_for(p, q, t, out),
            after.wf(),
            after.refreshing(*self, p as nat, t),
        ensures
            refreshed(
                self.vps(p as nat),
                after.vps(p as nat),
                p as nat,
                Scanned {
                    holds: holds_of(self.vps_of(p as nat), p as nat, q, t),
                    took: took_of(self.vps_of(p as nat), p as nat, q, t),
                    order: t.order,
                },
            ),
            framed(self, &after, p as nat),
    {
        let (n, vps) = (p as nat, self.vps_of(p as nat));
        let s = Scanned {
            holds: holds_of(vps, n, q, t),
            took: took_of(vps, n, q, t),
            order: t.order,
        };
        let views = after.vps_of(n);
        assert(self.part_wf(n));
        assert(views.dom() =~= vps.dom());
        assert forall|i: nat| #[trigger] views.contains_key(i) implies if s.holds.contains_key(i) {
            &&& views[i] == Vp { regs: views[i].regs, events: views[i].events, ..vps[i] }
            &&& settles(s.holds[i].after, views[i], n)
        } else {
            views[i] == vps[i]
        } by {
            if t.holds.contains_key(i) {
                assert(self.present(n, i));
                assert(self.entry_wf(n, i));
                self.lemma_account(p, q, i, t.holds[i]);
                lemma_left(vps[i], n, i, q, t.holds[i]);
            }
        }
        assert forall|c: nat, j: nat| #[trigger]
            after.parked_shut(c, j) == self.parked_shut(c, j) by {
            if j < MAX_VPS && c == n && t.holds.contains_key(j) {
                assert(self.present(n, j));
            }
        }
    }
}

} // verus!
