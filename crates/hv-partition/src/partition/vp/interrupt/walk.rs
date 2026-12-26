// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T7's steps for a finalized child's AssertVirtualInterrupt (0303h): the VP port's scan
//! (`ports::interrupt::finalized::scanned`) is hv-spec's execution of the call
//! (`hypercall::interrupt::scan::spec::execution`). It visits each VP that the scan held, in the
//! scan's order, where other CPUs' runs took the VP from its view to what its hold found, and
//! steps there as the model's `InterruptVisit` does, before the root's return. Other CPUs' runs
//! then take the return to the state that hv holds after the call, with the child's views that the
//! scan refreshed (`ports::interrupt::finalized::refreshed`).

use hv_spec::env::proofs::{lemma_runs_settle_refl, lemma_runs_settle_trans};
use hv_spec::env::runs_settle;
use hv_spec::hypercall::interrupt::proofs::flags;
use hv_spec::hypercall::interrupt::scan;
use hv_spec::hypercall::interrupt::scan::proofs::{lemma_execution, lemma_visit};
use hv_spec::hypercall::interrupt::scan::spec::{execution, wakes};
use hv_spec::hypercall::{Hypercall, returned, root_caller, valid};
use hv_spec::invariant::inv;
use hv_spec::prim::{CpuId, PartitionId, ROOT, VpIndex, VpRef};
use hv_spec::state::proofs::lemma_vp_update;
use hv_spec::state::{Event, Partition, Receipt, State, Vp};
use hv_spec::system::lock::guarded_alike;
use hv_spec::system::proofs::lemma_next;
use hv_spec::system::{Step, next};
use vstd::prelude::*;

use super::proofs::lemma_child;
use crate::partition::Partitions;
use crate::partition::vp::proofs::lemma_settles;
use crate::ports::interrupt::finalized::{Scanned, model, refreshed, scanned, settles};
use crate::ports::interrupt::spec::bits;
use crate::ports::interrupt::{FinalizedInterrupts, Outcome, Request};
use crate::ports::vps::{MAX_VPS, from_child};
use crate::ports::{AddressSpace, Iommu, RootEpt, Shootdown};

verus! {

/// State `base` once child `p`'s VPs at the first `k` positions of `order` became `f`'s.
spec fn upto(base: State, p: PartitionId, order: Seq<VpIndex>, f: Map<VpIndex, Vp>, k: nat) -> State
    decreases k,
{
    if k == 0 {
        base
    } else {
        let i = order[k - 1];
        upto(base, p, order, f, (k - 1) as nat).with_vp(VpRef { partition: p, index: i }, f[i])
    }
}

/// What `upto` changes: only child `p`'s VPs, each of which, if its hold in `h` sits below position
/// `k` of `order`, became `f`'s.
proof fn lemma_upto(
    base: State,
    p: PartitionId,
    order: Seq<VpIndex>,
    f: Map<VpIndex, Vp>,
    h: Map<VpIndex, scan::Hold>,
    k: nat,
)
    requires
        k <= order.len(),
        base.partitions.contains_key(p),
        forall|j: int|
            #![trigger order[j]]
            0 <= j < order.len() ==> h.contains_key(order[j]) && h[order[j]].at == j,
        forall|i: VpIndex| #[trigger]
            h.contains_key(i) ==> h[i].at < order.len() && order[h[i].at as int] == i
                && base.partitions[p].vps.contains_key(i),
    ensures
        ({
            let s = upto(base, p, order, f, k);
            let vps = base.partitions[p].vps;
            &&& s == State { partitions: s.partitions, ..base }
            &&& s.partitions.dom() == base.partitions.dom()
            &&& forall|r: PartitionId|
                #![trigger s.partitions[r]]
                s.partitions.contains_key(r) && r != p ==> s.partitions[r] == base.partitions[r]
            &&& s.partitions[p] == Partition { vps: s.partitions[p].vps, ..base.partitions[p] }
            &&& s.partitions[p].vps.dom() == vps.dom()
            &&& forall|i: VpIndex|
                #![trigger s.partitions[p].vps[i]]
                vps.contains_key(i) ==> s.partitions[p].vps[i] == if h.contains_key(i) && h[i].at
                    < k {
                    f[i]
                } else {
                    vps[i]
                }
        }),
    decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        lemma_upto(base, p, order, f, h, j);
        let (u, i) = (upto(base, p, order, f, j), order[j as int]);
        let s = upto(base, p, order, f, k);
        assert(s == u.with_vp(VpRef { partition: p, index: i }, f[i]));
        assert(s.partitions.dom() =~= base.partitions.dom());
        assert(s.partitions[p].vps.dom() =~= base.partitions[p].vps.dom());
        assert forall|x: VpIndex|
            #![trigger s.partitions[p].vps[x]]
            base.partitions[p].vps.contains_key(x) implies s.partitions[p].vps[x]
            == if h.contains_key(x) && h[x].at < k {
            f[x]
        } else {
            base.partitions[p].vps[x]
        } by {
            if x != i && h.contains_key(x) {
                assert(order[h[x].at as int] == x);
            }
        }
    }
}

/// A VP's second write in a row overwrites its first.
proof fn lemma_overwrite(s: State, v: VpRef, x: Vp, y: Vp)
    ensures
        s.with_vp(v, x).with_vp(v, y) == s.with_vp(v, y),
{
    let (a, b) = (s.with_vp(v, x).with_vp(v, y), s.with_vp(v, y));
    assert(a.partitions[v.partition].vps =~= b.partitions[v.partition].vps);
    assert(a.partitions =~= b.partitions);
}

/// A walk of hv-spec's call `q` from CPU `cpu` over child `p`'s VPs from `pre`, with holds `h`, in
/// `order`, which took the receipts `took`.
ghost struct Walk {
    pre: State,
    cpu: CpuId,
    p: PartitionId,
    q: scan::Request,
    order: Seq<VpIndex>,
    h: Map<VpIndex, scan::Hold>,
    took: Map<VpIndex, (nat, Receipt)>,
}

impl Walk {
    /// The holds are a run of the call from the root's CPU over the child's VPs in `pre`, each at
    /// its position in `order`, and each of which found the VP that its idle view settles to.
    spec fn wf(self) -> bool {
        let (h, order, vps) = (self.h, self.order, self.pre.partitions[self.p].vps);
        &&& inv(self.pre)
        &&& self.pre.partitions.contains_key(ROOT)
        &&& root_caller(self.pre, self.cpu)
        &&& valid(self.pre, self.q.call(self.p))
        &&& self.pre.partitions[self.p].phase is Finalized
        &&& self.q.run(self.p, vps.dom(), h, self.took)
        &&& forall|k: int|
            #![trigger order[k]]
            0 <= k < order.len() ==> h.contains_key(order[k]) && h[order[k]].at == k
        &&& forall|i: VpIndex| #[trigger]
            h.contains_key(i) ==> {
                &&& h[i].at < order.len()
                &&& order[h[i].at as int] == i
                &&& vps.contains_key(i)
                &&& vps[i].run is Idle
                &&& settles(vps[i], h[i].before, self.p)
            }
    }

    /// The VPs that the holds left, by index.
    spec fn afters(self) -> Map<VpIndex, Vp> {
        Map::new(self.h.dom(), |i: VpIndex| self.h[i].after)
    }

    /// The state once the walk visited the VPs at the first `k` positions of `order`.
    spec fn reached(self, k: nat) -> State {
        upto(self.pre, self.p, self.order, self.afters(), k)
    }

    /// The VP at position `k` of `order`.
    spec fn vp(self, k: nat) -> VpRef {
        VpRef { partition: self.p, index: self.order[k as int] }
    }

    /// Where the visit at position `k` finds its VP: what the earlier visits left, but the VP, as
    /// its hold found it.
    spec fn found(self, k: nat) -> State {
        self.reached(k).with_vp(self.vp(k), self.h[self.order[k as int]].before)
    }

    /// The visit at position `k`, as hv-spec's walk takes it (`Request::walk`).
    spec fn step(self, k: nat) -> Step {
        let i = self.order[k as int];
        Step::InterruptVisit {
            cpu: self.cpu,
            request: self.q,
            vp: self.vp(k),
            take: if self.took.contains_key(i) {
                Some(self.took[i])
            } else {
                None
            },
        }
    }

    /// The walk's visits, one per position of `order`, from where it found the VP to what it left.
    spec fn visits(self) -> Seq<scan::Visit> {
        Seq::new(
            self.order.len(),
            |k: int|
                scan::Visit {
                    index: self.order[k],
                    before: self.found(k as nat),
                    after: self.reached((k + 1) as nat),
                },
        )
    }

    /// The root's return once the walk visited every VP, for a VMCALL `len` bytes long.
    spec fn back(self, len: nat) -> State {
        returned(self.reached(self.order.len()), self.cpu, self.q.outcome(self.h, self.took), len)
    }

    /// The visit at position `k`: other CPUs' runs took the VP from what the earlier visits left to
    /// what its hold found, and the hold stepped there as hv-spec's `InterruptVisit` does.
    proof fn lemma_visited(self, k: nat)
        requires
            self.wf(),
            k < self.order.len(),
            inv(self.reached(k)),
        ensures
            runs_settle(self.reached(k), self.found(k), self.cpu),
            next(self.found(k), self.reached(k + 1), self.step(k)),
            inv(self.reached(k + 1)),
    {
        let (s, b, v, i) = (self.reached(k), self.found(k), self.vp(k), self.order[k as int]);
        let x = self.h[i];
        lemma_upto(self.pre, self.p, self.order, self.afters(), self.h, k);
        assert(s.vp(v) == self.pre.partitions[self.p].vps[i]);
        assert forall|e: Event| #[trigger] x.before.events.contains(e) implies s.permitted_source(
            v,
            e.source,
        ) && !(e.source is Pic) by {
            reveal(from_child);
        }
        lemma_vp_update(s, v, x.before);
        lemma_settles(s, b, v, self.cpu);
        lemma_visit(
            self.q,
            b,
            self.cpu,
            v,
            self.pre.partitions[self.p].vps.dom(),
            self.h,
            self.took,
        );
        lemma_overwrite(s, v, x.before, x.after);
        assert(self.reached(k + 1) == s.with_vp(v, self.afters()[i]));
        lemma_next(b, self.reached(k + 1), self.step(k));
    }

    /// Each state that the walk reaches meets hv-spec's invariant.
    proof fn lemma_inv(self, k: nat)
        requires
            self.wf(),
            k <= self.order.len(),
        ensures
            inv(self.reached(k)),
        decreases k,
    {
        if k > 0 {
            self.lemma_inv((k - 1) as nat);
            self.lemma_visited((k - 1) as nat);
        }
    }

    /// The walk from position `k` on is hv-spec's (`Request::walk`).
    proof fn lemma_walk(self, k: nat)
        requires
            self.wf(),
            k <= self.order.len(),
        ensures
            self.q.walk(
                self.reached(k),
                self.reached(self.order.len()),
                self.cpu,
                self.p,
                self.visits().skip(k as int),
                k,
                self.h,
                self.took,
            ),
        decreases self.order.len() - k,
    {
        hide(inv);
        let vs = self.visits();
        self.lemma_inv(k);
        if k == self.order.len() {
            lemma_runs_settle_refl(self.reached(k), self.cpu);
            assert(vs.skip(k as int).len() == 0);
        } else {
            self.lemma_walk(k + 1);
            self.lemma_visited(k);
            let (v, i) = (self.vp(k), self.order[k as int]);
            assert(vs.skip(k as int)[0] == vs[k as int]);
            assert(vs.skip(k as int).drop_first() =~= vs.skip((k + 1) as int));
            assert(self.h[i] == scan::Hold {
                at: k,
                before: self.found(k).vp(v),
                after: self.reached(k + 1).vp(v),
            });
        }
    }

    /// The walk's visits are hv-spec's steps of the call (`Request::steps`), from `pre` to where
    /// the holds left the VPs.
    proof fn lemma_steps(self)
        requires
            self.wf(),
        ensures
            self.q.steps(
                self.pre,
                self.reached(self.order.len()),
                self.cpu,
                self.p,
                self.visits(),
                self.h,
                self.took,
            ),
    {
        hide(inv);
        let (h, order, vs) = (self.h, self.order, self.visits());
        self.lemma_walk(0);
        assert(self.reached(0) == self.pre);
        assert(vs.skip(0) =~= vs);
        assert(vs.map_values(|v: scan::Visit| v.index) =~= order);
        assert forall|i: VpIndex| #[trigger] h.dom().contains(i) == order.to_set().contains(i) by {
            if h.contains_key(i) {
                assert(order[h[i].at as int] == i);
            }
            if order.contains(i) {
                let k = choose|k: int| 0 <= k < order.len() && order[k] == i;
                assert(h.contains_key(order[k]));
            }
        }
        assert(h.dom() =~= vs.map_values(|v: scan::Visit| v.index).to_set());
        reveal(scan::Request::steps);
    }

    /// The root's return ends hv-spec's execution of the call.
    proof fn lemma_back(self, len: nat)
        requires
            self.wf(),
        ensures
            execution(
                self.pre,
                self.back(len),
                self.cpu,
                Hypercall::Simple { call: self.q.call(self.p) },
                self.q.outcome(self.h, self.took),
                len,
                self.h,
            ),
            inv(self.back(len)),
    {
        let (end, n) = (self.reached(self.order.len()), self.order.len());
        let outcome = self.q.outcome(self.h, self.took);
        let step = Step::InterruptReturn {
            cpu: self.cpu,
            request: self.q,
            partition: self.p,
            outcome,
            len,
        };
        self.lemma_steps();
        self.lemma_inv(n);
        lemma_upto(self.pre, self.p, self.order, self.afters(), self.h, n);
        assert(next(end, self.back(len), step));
        lemma_execution(
            self.q,
            self.pre,
            end,
            self.back(len),
            self.cpu,
            self.p,
            len,
            self.visits(),
            self.h,
            self.took,
        );
        lemma_next(end, self.back(len), step);
    }

    /// Other CPUs' runs take the root's return to it with the VPs at the first `k` positions of
    /// `order` refreshed to their views `views`, each the VP that its hold left once other CPUs ran.
    proof fn lemma_settled(self, views: Map<VpIndex, Vp>, len: nat, k: nat)
        requires
            self.wf(),
            k <= self.order.len(),
            inv(self.back(len)),
            forall|i: VpIndex| #[trigger]
                self.h.contains_key(i) ==> {
                    &&& self.back(len).partitions[self.p].vps[i] == self.h[i].after
                    &&& self.h[i].after.run is Idle
                    &&& settles(self.h[i].after, views[i], self.p)
                },
            self.back(len).partitions[self.p] == (Partition {
                vps: self.back(len).partitions[self.p].vps,
                ..self.pre.partitions[self.p]
            }),
            self.back(len).partitions[self.p].vps.dom() == self.pre.partitions[self.p].vps.dom(),
        ensures
            inv(upto(self.back(len), self.p, self.order, views, k)),
            runs_settle(
                self.back(len),
                upto(self.back(len), self.p, self.order, views, k),
                self.cpu,
            ),
        decreases k,
    {
        let mid = self.back(len);
        if k == 0 {
            lemma_runs_settle_refl(mid, self.cpu);
        } else {
            let j = (k - 1) as nat;
            self.lemma_settled(views, len, j);
            let (r, t) = (
                upto(mid, self.p, self.order, views, j),
                upto(mid, self.p, self.order, views, k),
            );
            let (v, i) = (self.vp(j), self.order[j as int]);
            lemma_upto(mid, self.p, self.order, views, self.h, j);
            assert(r.vp(v) == self.h[i].after);
            assert(t == r.with_vp(v, views[i]));
            assert forall|e: Event| #[trigger]
                views[i].events.contains(e) implies r.permitted_source(v, e.source) && !(
            e.source is Pic) by {
                reveal(from_child);
            }
            lemma_vp_update(r, v, views[i]);
            lemma_settles(r, t, v, self.cpu);
            lemma_runs_settle_trans(mid, r, t, self.cpu);
        }
    }
}

/// T7 for the finalized call (`hv_spec::theorems::t7_hypercall_correctness`): the VP port's scan
/// `s` of child `p`, whose VPs `pre` shows as their idle views, for request `q` from CPU `cpu`, the
/// root's, with outcome `out` (`scanned`), is hv-spec's execution of the call from `pre` with the
/// scan's holds (`execution`), to `mid`, the root's return from `scan_end`: one `InterruptVisit` at
/// each VP that the scan held, in the scan's order, at the VP as its hold found it, once other CPUs ran
/// (`env::runs_settle`). Other CPUs' runs then take `mid` to the root's return from `pre` with the
/// child's views `views`, which the scan refreshed (`refreshed`): the state that hv holds once the
/// call returns.
pub(crate) proof fn lemma_executed(
    pre: State,
    cpu: CpuId,
    p: PartitionId,
    q: Request,
    s: Scanned,
    out: Outcome,
    views: Map<VpIndex, Vp>,
    len: nat,
) -> (mid: State)
    requires
        inv(pre),
        root_caller(pre, cpu),
        valid(pre, q@.call(p)),
        pre.partitions[p].phase is Finalized,
        forall|i: VpIndex| #[trigger]
            pre.partitions[p].vps.contains_key(i) ==> pre.partitions[p].vps[i].run is Idle,
        scanned(pre.partitions[p].vps, p, q, s, out),
        refreshed(pre.partitions[p].vps, views, p, s),
    ensures
        execution(
            pre,
            mid,
            cpu,
            Hypercall::Simple { call: q@.call(p) },
            q@.outcome(model(s.holds), s.took),
            len,
            model(s.holds),
        ),
        mid == returned(scan_end(pre, cpu, p, q, s), cpu, q@.outcome(model(s.holds), s.took), len),
        runs_settle(
            mid,
            returned(
                pre.with_partition(p, Partition { vps: views, ..pre.partitions[p] }),
                cpu,
                q@.outcome(model(s.holds), s.took),
                len,
            ),
            cpu,
        ),
{
    let w = Walk { pre, cpu, p, q: q@, order: s.order, h: model(s.holds), took: s.took };
    let (h, order, vps) = (w.h, w.order, pre.partitions[p].vps);
    let (n, mid) = (order.len(), w.back(len));
    // The scan in the walk's terms.
    assert(h.dom() =~= s.holds.dom());
    assert forall|i: VpIndex| #[trigger] h.contains_key(i) implies {
        &&& h[i].at < n
        &&& order[h[i].at as int] == i
        &&& vps.contains_key(i)
        &&& vps[i].run is Idle
        &&& settles(vps[i], h[i].before, p)
        &&& h[i].after.run is Idle
        &&& settles(h[i].after, views[i], p)
    } by {
        assert(s.holds.contains_key(i));
        assert(h.dom().contains(i));
        assert(views.contains_key(i));
    }
    assert forall|k: int| #![trigger order[k]] 0 <= k < n implies h.contains_key(order[k])
        && h[order[k]].at == k by {
        assert(s.holds.contains_key(order[k]));
    }
    assert(w.wf());
    w.lemma_back(len);
    // Other CPUs' runs refresh the held VPs to their views, and `post` shows the others as `pre`.
    lemma_upto(pre, p, order, w.afters(), h, n);
    assert(pre.partitions.contains_key(ROOT));
    assert(mid.partitions[p] == w.reached(n).partitions[p]);
    assert forall|i: VpIndex| #[trigger] h.contains_key(i) implies mid.partitions[p].vps[i]
        == h[i].after by {
        assert(w.afters()[i] == h[i].after);
    }
    w.lemma_settled(views, len, n);
    let post = pre.with_partition(p, Partition { vps: views, ..pre.partitions[p] });
    let settled = upto(mid, p, order, views, n);
    lemma_upto(mid, p, order, views, h, n);
    assert(settled.partitions[p].vps =~= views);
    assert(settled.partitions =~= returned(post, cpu, q@.outcome(h, s.took), len).partitions);
    mid
}

/// The state once the walk of scan `s` of child `p`, for request `q` from CPU `cpu`, from `pre`, has
/// visited every VP that the scan held: the root returns from it (`lemma_executed`'s `mid`), whatever
/// the VMCALL's length.
pub(crate) closed spec fn scan_end(
    pre: State,
    cpu: CpuId,
    p: PartitionId,
    q: Request,
    s: Scanned,
) -> State {
    Walk { pre, cpu, p, q: q@, order: s.order, h: model(s.holds), took: s.took }.reached(
        s.order.len(),
    )
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: FinalizedInterrupts> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// The state that hv holds once the table `self` scanned child `p` from `pre`: `pre` with the
    /// child's views that the scan refreshed (`Partitions::refreshed_interrupt`).
    pub(crate) closed spec fn scanned_post(&self, pre: State, p: PartitionId) -> State {
        pre.with_partition(p, Partition { vps: self.vps.vps(p), ..pre.partitions[p] })
    }
}

/// T7 for the table's finalized call: the table `before`, which refined `pre`, scanned child `p`
/// for request `q` with outcome `out` (`Partitions::scanned_interrupt`), leaving `after`, which only
/// refreshed the child's views (`Partitions::refreshed_interrupt`). `after` refines the state that
/// hv holds after the call (`scanned_post`), which is alike `pre` in what the table's lock guards,
/// and the outcome's wake bitmap is the scan's wake set. If CPU `cpu` runs the root at CPL 0 in
/// `pre`, then for a VMCALL of any length, the scan is hv-spec's execution of the call from `pre`
/// with the scan's holds, to the root's return from `scan_end`, from where other CPUs' runs reach
/// the root's return from the state that hv holds.
pub(crate) proof fn lemma_finalized<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: FinalizedInterrupts,
>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    cpu: CpuId,
    p: PartitionId,
    q: Request,
    s: Scanned,
    out: Outcome,
)
    requires
        before.refines(pre),
        inv(pre),
        valid(pre, q@.call(p)),
        pre.partitions[p].phase is Finalized,
        p <= u16::MAX,
        before.scanned_interrupt(p as u16, q, s, out),
        after.refreshed_interrupt(before, pre, p as u16, s),
    ensures
        after.refines(after.scanned_post(pre, p)),
        guarded_alike(pre, after.scanned_post(pre, p)),
        bits(out.wake) == flags(wakes(model(s.holds), s.took), MAX_VPS as nat),
        root_caller(pre, cpu) ==> forall|len: nat|
            #![trigger returned(scan_end(pre, cpu, p, q, s), cpu, q@.outcome(model(s.holds), s.took), len)]
            {
                let outcome = q@.outcome(model(s.holds), s.took);
                let mid = returned(scan_end(pre, cpu, p, q, s), cpu, outcome, len);
                &&& execution(
                    pre,
                    mid,
                    cpu,
                    Hypercall::Simple { call: q@.call(p) },
                    outcome,
                    len,
                    model(s.holds),
                )
                &&& runs_settle(mid, returned(after.scanned_post(pre, p), cpu, outcome, len), cpu)
            },
{
    lemma_child(before, pre, p);
    let vps = pre.partitions[p].vps;
    assert forall|i: VpIndex| #[trigger] vps.contains_key(i) implies vps[i].run is Idle by {
        assert(before.vps.vps(p)[i].run is Idle);
    }
    let views = after.vps.vps(p);
    assert(after.scanned_post(pre, p).partitions.dom() =~= pre.partitions.dom());
    if root_caller(pre, cpu) {
        let outcome = q@.outcome(model(s.holds), s.took);
        assert forall|len: nat|
            #![trigger returned(scan_end(pre, cpu, p, q, s), cpu, outcome, len)]
            {
                let mid = returned(scan_end(pre, cpu, p, q, s), cpu, outcome, len);
                &&& execution(
                    pre,
                    mid,
                    cpu,
                    Hypercall::Simple { call: q@.call(p) },
                    outcome,
                    len,
                    model(s.holds),
                )
                &&& runs_settle(mid, returned(after.scanned_post(pre, p), cpu, outcome, len), cpu)
            } by {
            lemma_executed(pre, cpu, p, q, s, out, views, len);
        }
    }
}

} // verus!
