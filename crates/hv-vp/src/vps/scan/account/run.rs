// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_partition::ports::interrupt::finalized::{Scanned, model, scanned, settles};
use hv_partition::ports::interrupt::{Kind, Request as PortRequest};
use hv_partition::ports::spec::stage_b;
use hv_partition::ports::vps::Vps;
use hv_spec::abi::apic::software_enabled;
use hv_spec::hypercall::interrupt::proofs::{flags, lemma_least};
use hv_spec::hypercall::interrupt::scan::Request;
use hv_spec::hypercall::interrupt::scan::spec::wakes;
use hv_spec::hypercall::interrupt::{input_valid, names, takes};
use hv_spec::prim::{VpIndex, VpRef};
use hv_spec::state::{Event, IrqSource, Phase, Vp};
use hv_virt::block::ControlBlock;
use vstd::prelude::*;

use super::{held_request, holds_of, seen, take, took_of, visit};
use crate::directory::interrupt::Outcome;
use crate::directory::ipi::spec::bits;
use crate::directory::{MAX_VPS, Records};
use crate::record::Record;
use crate::vps::scan::Scan;
use crate::vps::scan::spec::woke;
use crate::vps::{Blocks, Children};

verus! {

/// Each of scan `t`'s holds for `q`, of child `p`'s VPs, whose views are `vps`, in hv-spec's terms
/// (`proofs::lemma_account`): it found the VP `seen`, which its view settles to, and observed the
/// request that it holds (`held_request`) there, with the receipt that it took (`take`) and its wake
/// (`woke`). A lowest-priority hold took the interrupt exactly if the request names the VP and its
/// vLAPIC is software-enabled.
spec fn found(vps: Map<nat, Vp>, p: nat, q: PortRequest, t: Scan) -> bool {
    forall|i: nat| #[trigger]
        t.holds.contains_key(i) ==> {
            let x = seen(vps[i], t.holds[i].entries.0.value()->Some_0);
            &&& settles(vps[i], x, p)
            &&& visit(t.holds[i]).observation(
                x,
                VpRef { partition: p, index: i },
                held_request(q),
                take(q, t.holds[i]),
                woke(t.holds[i].receipt),
                None,
            )
            &&& q.kind is LowestPriority ==> (t.holds[i].receipt is Taken) == (names(
                x,
                q@.kind,
                q.dest,
                q.logical,
            ) && software_enabled(x.regs))
        }
}

/// Lowest priority took the interrupt at most at the scan's stop, and did there.
spec fn stopped(q: PortRequest, t: Scan) -> bool {
    &&& t.stop matches Some(w) ==> q.kind is LowestPriority && t.holds.contains_key(w)
        && t.holds[w].receipt is Taken
    &&& q.kind is LowestPriority ==> forall|j: nat| #[trigger]
        t.holds.contains_key(j) && t.stop != Some(j) ==> !(t.holds[j].receipt is Taken)
}

/// The VPs that hv-spec's call names among scan `t`'s holds are those whose holds weren't misses,
/// and it stops where the scan did. Its receivers are then the named VPs, but for lowest priority
/// the stop, or, if none, the first named VP, whose hold dropped the interrupt.
proof fn lemma_receivers(vps: Map<nat, Vp>, p: nat, q: PortRequest, t: Scan)
    requires
        found(vps, p, q, t),
        stopped(q, t),
    ensures
        ({
            let h = model(holds_of(vps, p, q, t));
            &&& forall|i: nat| #[trigger]
                q@.named(h).contains(i) == (t.holds.contains_key(i) && !(
                t.holds[i].receipt is NotNamed))
            &&& q@.stop(h) == t.stop
            &&& forall|i: nat| #[trigger]
                q@.receivers(h).contains(i) ==> t.holds.contains_key(i) && take(
                    q,
                    t.holds[i],
                ) is Some
            &&& forall|i: nat| #[trigger]
                t.holds.contains_key(i) && !q@.receivers(h).contains(i) ==> (take(
                    q,
                    t.holds[i],
                ) matches Some(r) ==> r.1 is Dropped)
        }),
{
    let h = model(holds_of(vps, p, q, t));
    let m = q@;
    assert((m.kind is LowestPriority) == (q.kind is LowestPriority)) by {
        match q.kind {
            Kind::Fixed | Kind::LowestPriority | Kind::Nmi | Kind::Lint0 | Kind::Lint1 => {},
        }
    }
    assert(h.dom() =~= t.holds.dom());
    assert forall|i: nat| #[trigger]
        m.named(h).contains(i) == (t.holds.contains_key(i) && !(
        t.holds[i].receipt is NotNamed)) by {
        if t.holds.contains_key(i) {
            assert(t.holds.contains_key(i));
        }
    }
    if q.kind is LowestPriority {
        let enabled = m.enabled(h);
        assert forall|i: nat| #[trigger]
            enabled.contains(i) == (t.holds.contains_key(i) && t.holds[i].receipt is Taken) by {
            if t.holds.contains_key(i) {
                assert(t.holds.contains_key(i));
            }
        }
        lemma_least(enabled);
        lemma_least(m.named(h));
        if let Some(w) = t.stop {
            assert(enabled.contains(w));
        } else {
            assert(enabled =~= Set::<nat>::empty());
        }
    }
    assert forall|i: nat| #[trigger]
        t.holds.contains_key(i) && !m.receivers(h).contains(i) implies (take(
        q,
        t.holds[i],
    ) matches Some(r) ==> r.1 is Dropped) by {
        assert(t.holds.contains_key(i));
    }
}

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    /// Scan `t` of finalized child `p`'s VPs, all stage B, for valid request `q`, with outcome
    /// `out` (`scanned_for`), in hv-spec's terms (hv-partition's `finalized::scanned`): with its
    /// holds (`holds_of`) and the receipts of hv-spec's receivers (`took_of`), it's a run of
    /// hv-spec's call over the child's VPs, whose holds found the VPs that their views settle to,
    /// with the outcome's wake set and empty destination. A lowest-priority scan's receiver is the
    /// VP that it stopped at, or, if none took the interrupt, the first that it named, whose hold
    /// dropped it. A named VP that it passed over took no receipt of hv-spec's, and its hold left it
    /// as it was. Its holds sit at their positions in its order.
    pub(in crate::vps) proof fn lemma_scanned(&self, p: u16, q: PortRequest, t: Scan, out: Outcome)
        requires
            self.wf(),
            self.phase(p as nat) == Some(Phase::Finalized),
            input_valid(q@.kind, q.logical, q.vector as nat),
            forall|i: nat| #[trigger]
                self.vps_of(p as nat).contains_key(i) ==> stage_b(self.vps_of(p as nat)[i]),
            self.scanned_for(p, q, t, out),
        ensures
            scanned(
                self.vps_of(p as nat),
                p as nat,
                q,
                Scanned {
                    holds: holds_of(self.vps_of(p as nat), p as nat, q, t),
                    took: took_of(self.vps_of(p as nat), p as nat, q, t),
                    order: t.order,
                },
                out,
            ),
    {
        let (n, vps) = (p as nat, self.vps_of(p as nat));
        let (h, took) = (model(holds_of(vps, n, q, t)), took_of(vps, n, q, t));
        let m = q@;
        let members = vps.dom();
        assert((m.kind is LowestPriority) == (q.kind is LowestPriority)) by {
            match q.kind {
                Kind::Fixed | Kind::LowestPriority | Kind::Nmi | Kind::Lint0 | Kind::Lint1 => {},
            }
        }
        assert forall|i: nat| #[trigger] t.holds.contains_key(i) implies members.contains(i) by {
            assert(t.holds.dom().contains(i));
        }
        assert(found(vps, n, q, t)) by {
            assert forall|i: nat| #[trigger] t.holds.contains_key(i) implies {
                let x = seen(vps[i], t.holds[i].entries.0.value()->Some_0);
                &&& settles(vps[i], x, n)
                &&& visit(t.holds[i]).observation(
                    x,
                    VpRef { partition: n, index: i },
                    held_request(q),
                    take(q, t.holds[i]),
                    woke(t.holds[i].receipt),
                    None,
                )
                &&& q.kind is LowestPriority ==> (t.holds[i].receipt is Taken) == (names(
                    x,
                    q@.kind,
                    q.dest,
                    q.logical,
                ) && software_enabled(x.regs))
            } by {
                assert(members.contains(i));
                self.lemma_account(p, q, i, t.holds[i]);
            }
        }
        lemma_receivers(vps, n, q, t);
        assert(h.dom() =~= t.holds.dom());
        assert(took.dom() =~= m.receivers(h));
        reveal(Request::allows);
        // The run: its VPs, in order, each one's receipt, and what each hold left.
        assert forall|i: VpIndex, j: VpIndex|
            #![trigger h[i], h[j]]
            h.contains_key(i) && h.contains_key(j) && i < j implies h[i].at < h[j].at by {
            let (a, b) = (t.holds[i].at, t.holds[j].at);
            if b < a {
                assert(t.order[b as int] < t.order[a as int]);
            }
        }
        assert forall|i: VpIndex| #[trigger] took.contains_key(i) implies takes(
            h[i].before,
            m.kind,
            m.vector,
            m.level,
            took[i],
        ) by {
            assert(t.holds.contains_key(i));
        }
        assert forall|i: VpIndex| #[trigger] h.contains_key(i) implies h[i].after
            == if took.contains_key(i) {
            hv_spec::env::received(
                h[i].before,
                VpRef { partition: n, index: i },
                Event { source: IrqSource::Vmm, vector: took[i].0 },
                took[i].1,
            )
        } else {
            h[i].before
        } by {
            assert(t.holds.contains_key(i));
        }
        assert(m.run(n, members, h, took));
        // Each hold at its position in the scan's order.
        let held = holds_of(vps, n, q, t);
        assert forall|k: int|
            #![trigger t.order[k]]
            0 <= k < t.order.len() implies held.contains_key(t.order[k]) && held[t.order[k]].at
            == k by {
            assert(t.holds.contains_key(t.order[k]));
        }
        assert forall|i: VpIndex| #[trigger] held.contains_key(i) implies held[i].at < t.order.len()
            && t.order[held[i].at as int] == i by {
            assert(t.holds.contains_key(i));
        }
        // What the scan returns: the wake set and the empty destination.
        assert forall|i: int| 0 <= i < MAX_VPS implies #[trigger] bits(out.wake)[i] == flags(
            wakes(h, took),
            MAX_VPS as nat,
        )[i] by {
            if t.holds.contains_key(i as nat) {
                assert(t.holds.contains_key(i as nat));
            }
        }
        assert(bits(out.wake) =~= flags(wakes(h, took), MAX_VPS as nat));
        if out.empty_destination {
            assert(m.named(h) =~= Set::<nat>::empty());
        } else {
            let j = choose|j: nat| #[trigger]
                t.holds.contains_key(j) && !(t.holds[j].receipt is NotNamed);
            assert(m.named(h).contains(j));
        }
    }
}

} // verus!
