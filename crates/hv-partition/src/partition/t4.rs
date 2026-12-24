// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T4 for the caches that hv's CPUs really hold (§4.5), assembled where the partition table keeps
//! what it needs: hv-shootdown's protocol state, part of which only the table's calls change
//! (`Shootdown::ops`, `gens`, `last`), the coverage of every partition's EPT (`covers`), and
//! paging-ept's `lemma_caches`, which turns them into hv-spec's invariant for the CPUs' caches.
//!
//! When a call returns, hv-spec asks of the CPUs' caches only its invariant (`caches_settle`), so
//! the run loop takes hv-spec's view of each CPU that is inside the partition that it runs to be
//! the protocol's (`settle`, `lemma_settle`), however the call and the other CPUs moved the
//! generations and the history meanwhile.
//!
//! The table's view of the children's VPs is the lock holder's (`Vps::vps`): which VPs there are,
//! each idle (`wf`), with its registers, activity, events, and window request as the lock holder
//! last read them, since dispatches run VPs without the lock. hv-spec's state is the table's view
//! with what the dispatches run and ran laid over those VPs: the VPs that they run are `Running`,
//! their CPUs inside them, and each VP's registers, activity, events, and window request the
//! dispatches', its run page and CPUID table the table's, as the VPs of a child in setup are
//! (`runs`, `ran`, which `unrun` undoes). The table's view has no VP marked by a remote flush and no
//! flush that waits, which are the dispatches' too.
//! A state that the table refines is its own view, so the table runs it too (`lemma_unrun`). It
//! then runs every state that agrees with that view in what its lock guards (`lemma_runs_alike`),
//! and the machine's is one, whatever the other CPUs' dispatches do (hv-spec's `system::lock`).

use hv_shootdown::protocol::{Phase, ShootdownProtocol};
use hv_shootdown::refinement::proofs::{lemma_caches, lemma_cpu_tlbs, lemma_inv_tlbs_cpus};
use hv_shootdown::refinement::{History, abs_cpu, covered, cpu_tlbs_ok, holds, protocol_ok};
use hv_spec::env::caches_settle;
use hv_spec::env::proofs::lemma_caches_settle_inv;
use hv_spec::hypercall::root_caller;
use hv_spec::invariant::{inv, inv_tlbs};
use hv_spec::prim::*;
use hv_spec::state::proofs::lemma_vp_update;
use hv_spec::state::{IotlbEntry, Partition, State, TlbEntry, Vp};
use hv_spec::system::lock::proofs::calls::lemma_alike_sym;
use hv_spec::system::lock::proofs::{lemma_alike_trans, lemma_vp_alike};
use hv_spec::system::lock::{guarded_alike, partition_alike, vp_alike};
use vstd::prelude::*;

use super::spec::*;
use super::*;

verus! {

/// VPs `vps` are the VPs `table` with what dispatches run and ran on them: the same VPs, each with
/// the same run page and CPUID table, which only calls under the table's lock change, and with its
/// run state, registers, activity, events, and window request the dispatches' (as hv-spec's
/// `env::vps_run` lets a running VP change them).
pub open spec fn ran(table: Map<VpIndex, Vp>, vps: Map<VpIndex, Vp>) -> bool {
    &&& vps.dom() == table.dom()
    &&& forall|i: VpIndex| #![trigger vps[i]] vps.contains_key(i) ==> vp_alike(table[i], vps[i])
}

/// hv-spec's state `st` with each of its CPUs that protocol state `s` has inside the partition that
/// `st` has it run taken to be the protocol's (`abs_cpu`, over history `h`), in the mode that `st`
/// gives it, and the other CPUs as `st` has them: those that `s` doesn't have inside a partition
/// or doesn't have at all, and those that `st` took back to the root at their dispatch's park
/// while `s` still has them inside the child, until their next enter.
pub open spec fn settle(st: State, s: ShootdownProtocol::State, h: History) -> State {
    State {
        cpus: Map::new(
            st.cpus.dom(),
            |c: CpuId|
                if s.local.contains_key(c) && s.local[c].phase == (Phase::Inside {
                    p: st.running(c).partition,
                }) {
                    abs_cpu(s, h, c, st.cpus[c].mode)
                } else {
                    st.cpus[c]
                },
        ),
        ..st
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The fields of shootdown protocol state `s` that only the table's calls change, under its
    /// lock, are the table's: what each identifier is doing, its generation, and the last
    /// generation.
    pub open(super) spec fn agrees(&self, s: ShootdownProtocol::State) -> bool {
        &&& s.ops == self.cpus.ops()
        &&& s.gens == self.cpus.gens()
        &&& s.last == self.cpus.last()
    }

    /// hv-spec's state `st` with each child's VPs as the table's view has them (`Vps::vps`): idle,
    /// and as the lock holder last read them, with no VP marked by a remote flush, and no flush that
    /// waits. What the dispatches run and ran on them, which `st` lays over the table's view, is
    /// taken off. The CPUs keep their modes, which the table doesn't constrain.
    pub open(super) spec fn unrun(&self, st: State) -> State {
        State {
            partitions: Map::new(
                st.partitions.dom(),
                |p: PartitionId|
                    if p == ROOT {
                        st.partitions[p]
                    } else {
                        Partition {
                            vps: self.vps.vps(p),
                            stale: Set::empty(),
                            flushes: Map::empty(),
                            ..st.partitions[p]
                        }
                    },
            ),
            ..st
        }
    }

    /// The table refines hv-spec's state `st` with what the dispatches run and ran taken off
    /// (`unrun`), and each child's VPs are the table's but for what a dispatch changes (`ran`),
    /// and exactly the table's in setup, when no dispatch runs them: `st` is the table's view with
    /// the VPs that the dispatches run `Running`, the CPUs that run them inside them, and each VP's
    /// registers, activity, events, and window request the dispatches', as are the marks that a
    /// child's remote flush leaves until the marked VPs enter, and the flushes that wait. It is a
    /// compatibility check: it bounds which fields may differ from the table's, not that a dispatch
    /// made them differ (it takes an idle VP of a finalized child with another window request, say).
    /// The dispatches' steps do keep it (`lemma_runs_alike`), since none needs the table's lock.
    pub open(super) spec fn runs(&self, st: State) -> bool {
        &&& self.refines(self.unrun(st))
        &&& forall|p: PartitionId| #[trigger]
            st.partitions.contains_key(p) && p != ROOT ==> {
                &&& ran(self.vps.vps(p), st.partitions[p].vps)
                &&& st.partitions[p].phase is Setup ==> st.partitions[p].vps == self.vps.vps(p)
            }
    }

    /// A state that the table refines is its own view (`unrun`), so the table `runs` it.
    pub proof fn lemma_unrun(&self, st: State)
        requires
            self.refines(st),
        ensures
            self.unrun(st) == st,
            self.runs(st),
    {
        let u = self.unrun(st);
        assert forall|p: PartitionId| #[trigger]
            st.partitions.contains_key(p) implies u.partitions[p] == st.partitions[p] by {
            if p != ROOT {
                assert(st.partitions[p].vps == self.vps.vps(p));
            }
        }
        assert(u.partitions =~= st.partitions);
    }

    /// The table that `runs` a state runs every one that is alike it in what the table's lock
    /// guards (`guarded_alike`). So the table runs the machine's state between two holds, and at
    /// the end of one: the steps that don't need the lock leave states alike (hv-spec's
    /// `system::lock::proofs::lemma_step_alike`), and so does the holder's call, taken from the
    /// table's view and from the machine's state (`system::lock::proofs::calls`).
    pub proof fn lemma_runs_alike(&self, st: State, st2: State)
        requires
            self.runs(st),
            guarded_alike(st, st2),
        ensures
            self.runs(st2),
    {
        let u = self.unrun(st);
        let u2 = self.unrun(st2);
        assert(u.partitions.contains_key(ROOT));
        assert(partition_alike(ROOT, st.partitions[ROOT], st2.partitions[ROOT]));
        assert(u2.partitions.dom() =~= u.partitions.dom());
        assert forall|p: PartitionId|
            p != ROOT && #[trigger] u.partitions.contains_key(p) implies u2.partitions[p]
            == u.partitions[p] by {
            assert(partition_alike(p, st.partitions[p], st2.partitions[p]));
        }
        assert forall|p: PartitionId| #[trigger] self.live(p) implies u2.partitions[p]
            == self.child_view(p) by {
            assert(u.partitions.contains_key(p));
        }
        assert forall|i: VpIndex| #[trigger]
            u2.partitions[ROOT].vps.contains_key(
                i,
            ) implies u2.partitions[ROOT].vps[i].run_page.is_empty() by {
            assert(u.partitions[ROOT].vps.contains_key(i));
            assert(vp_alike(u.partitions[ROOT].vps[i], u2.partitions[ROOT].vps[i]));
        }
        assert(self.represents(u2));
        assert forall|p: PartitionId| #[trigger]
            st2.partitions.contains_key(p) && p != ROOT implies {
            &&& ran(self.vps.vps(p), st2.partitions[p].vps)
            &&& st2.partitions[p].phase is Setup ==> st2.partitions[p].vps == self.vps.vps(p)
        } by {
            assert(st.partitions.contains_key(p));
            assert(partition_alike(p, st.partitions[p], st2.partitions[p]));
            assert forall|i: VpIndex|
                #![trigger st2.partitions[p].vps[i]]
                st2.partitions[p].vps.contains_key(i) implies vp_alike(
                self.vps.vps(p)[i],
                st2.partitions[p].vps[i],
            ) by {
                assert(vp_alike(st.partitions[p].vps[i], st2.partitions[p].vps[i]));
            }
        }
    }

    /// The view from which CPU `c` makes its next call, while it runs the root at CPL 0 in the
    /// machine's state `st`: `view`, which the last hold left, with the root's VP on `c` as `st` has
    /// it. That VP has run since, so `view` may not have it at CPL 0, which the account of a call
    /// needs (`root_caller`). The table keeps nothing of the root's VPs (`represents`), so it
    /// refines the new view, too, and the lock guards nothing of what changes.
    pub proof fn lemma_next_call(&self, view: State, st: State, c: CpuId) -> (v: State)
        requires
            self.refines(view),
            inv(view),
            guarded_alike(view, st),
            inv(st),
            root_caller(st, c),
        ensures
            self.refines(v),
            inv(v),
            guarded_alike(v, st),
            v.cpus.dom() == view.cpus.dom(),
            root_caller(v, c),
    {
        let root = VpRef { partition: ROOT, index: c };
        let x = st.vp(root);
        let v = view.with_vp(root, x);
        assert(view.has_vp(root) && st.has_vp(root));
        assert(partition_alike(ROOT, view.partitions[ROOT], st.partitions[ROOT]));
        assert(vp_alike(view.vp(root), x));
        lemma_vp_update(view, root, x);
        lemma_vp_alike(view, root, x);
        lemma_alike_sym(view, v);
        lemma_alike_trans(v, view, st);
        // The table's view has every child's VP idle, so no CPU is inside a child in it.
        if view.cpus[c].mode is Child {
            let w = view.cpus[c].mode->vp;
            assert(view.partitions[w.partition] == self.child_view(w.partition));
            assert(self.vps.vps(w.partition)[w.index].run is Idle);
        }
        assert(self.represents(v));
        v
    }

    /// The caches that the CPUs really hold are `reads`, as far as T4 needs, while the table refines
    /// `st`, for state `s` of hv-shootdown's protocol: its invariant holds and its fields that the
    /// table's lock holds are the table's, hv-spec's CPUs are the protocol's, each in the partition
    /// that it runs, the IOTLBs cache only current translations, and every CPU reads each
    /// partition's EPT only from the memories from the one at which a generation that it flushed
    /// began (O1). These are `lemma_t4`'s premises; hv-hypercall's `Model::caches` is that some `s`
    /// meets them.
    pub open spec fn caches_from(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        reads: spec_fn(CpuId) -> Set<TlbEntry>,
    ) -> bool {
        &&& protocol_ok(s)
        &&& self.agrees(s)
        &&& forall|c: CpuId| #[trigger]
            st.cpus.contains_key(c) ==> {
                &&& s.local.contains_key(c)
                &&& st.cpus[c] == abs_cpu(s, self.history(), c, st.cpus[c].mode)
                &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
            }
        &&& forall|e: IotlbEntry| #[trigger] st.iotlb.contains(e) ==> st.iotlb_current(e)
        &&& forall|c: CpuId, e: TlbEntry|
            st.cpus.contains_key(c) && #[trigger] reads(c).contains(e) ==> exists|t: nat, k: int|
                #![trigger s.local[c].tlb.contains((e.partition, t)), self.memories(e.partition)[k]]
                {
                    &&& s.local[c].tlb.contains((e.partition, t))
                    &&& self.start(e.partition, t) <= k < self.memories(e.partition).len()
                    &&& holds(self.memories(e.partition)[k], e.gfn, e.mapping)
                }
    }

    /// T4 between calls, for the caches that the CPUs really hold, `reads`: hv-spec's invariant
    /// for the CPUs' caches holds of `st`, which the table refines, and what each CPU really
    /// caches is within what hv-spec's CPU caches. It holds of any state `s` of the shootdown
    /// protocol whose invariant holds and whose fields that only the table's calls change are the
    /// table's, when hv-spec's CPUs are the protocol's, each in the partition that it runs, the
    /// IOTLBs cache only current translations, and every CPU reads each partition's EPT only from
    /// the memories from the one at which a generation that it flushed began (O1).
    pub proof fn lemma_t4(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        reads: spec_fn(CpuId) -> Set<TlbEntry>,
    )
        requires
            self.refines(st),
            protocol_ok(s),
            self.agrees(s),
            forall|c: CpuId| #[trigger]
                st.cpus.contains_key(c) ==> {
                    &&& s.local.contains_key(c)
                    &&& st.cpus[c] == abs_cpu(s, self.history(), c, st.cpus[c].mode)
                    &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
                },
            forall|e: IotlbEntry| #[trigger] st.iotlb.contains(e) ==> st.iotlb_current(e),
            forall|c: CpuId, e: TlbEntry|
                st.cpus.contains_key(c) && #[trigger] reads(c).contains(e) ==> exists|
                    t: nat,
                    k: int,
                |
                    #![trigger s.local[c].tlb.contains((e.partition, t)), self.memories(e.partition)[k]]
                    {
                        &&& s.local[c].tlb.contains((e.partition, t))
                        &&& self.start(e.partition, t) <= k < self.memories(e.partition).len()
                        &&& holds(self.memories(e.partition)[k], e.gfn, e.mapping)
                    },
        ensures
            inv_tlbs(st),
            forall|c: CpuId| #[trigger] st.cpus.contains_key(c) ==> reads(c) <= st.cpus[c].tlb,
    {
        self.cpus.lemma_view();
        let h = self.history();
        let mems = |p: PartitionId| self.memories(p);
        let from = |p: PartitionId, t: nat| self.start(p, t);
        // Between calls, no unmap is in progress, and no retirement is.
        assert forall|p: nat| #[trigger] s.ops.contains_key(p) implies s.ops[p] is Live
            || s.ops[p] is Free by {
            assert(!self.cpus.pending(p));
        }
        // The protocol's live identifiers are the partitions: the root and the children.
        assert forall|p: PartitionId| #[trigger]
            st.partitions.contains_key(p) <==> s.ops.contains_key(p) && s.ops[p] is Live by {
            if s.ops.contains_key(p) && s.ops[p] is Live {
                assert(self.cpus.generation(p) is Some);
            }
        }
        assert forall|p: PartitionId| #[trigger] st.partitions.contains_key(p) implies {
            &&& st.partitions[p].ept_gen == s.gens[p]
            &&& h.contains_key((p, s.gens[p]))
            &&& h[(p, s.gens[p])] == st.aspace(p)
        } by {
            self.lemma_covered(st, p, 0);
        }
        // Each pair in a CPU's TLB is of a live partition, at a generation up to the partition's,
        // whose EPT is covered from where that generation began.
        assert forall|c: CpuId, p: PartitionId, t: nat|
            st.cpus.contains_key(c) && #[trigger] s.local[c].tlb.contains((p, t)) implies covered(
            mems(p),
            from(p, t),
            h,
            p,
            t,
            s.gens[p],
        ) by {
            assert(s.local[c].ok(s.gens, s.last));
            assert(s.ops.contains_key(p));
            if s.ops[p] is Free {
                assert(s.local[c].clean(p));
            }
            self.lemma_covered(st, p, t);
        }
        lemma_caches(s, h, st, mems, from, reads);
    }

    /// `lemma_t4` for some state of the protocol that meets its premises: hv-hypercall's
    /// `Model::lemma_t4`.
    pub proof fn lemma_t4_caches(&self, st: State, reads: spec_fn(CpuId) -> Set<TlbEntry>)
        requires
            self.refines(st),
            exists|s: ShootdownProtocol::State| self.caches_from(st, s, reads),
        ensures
            inv_tlbs(st),
            forall|c: CpuId| #[trigger] st.cpus.contains_key(c) ==> reads(c) <= st.cpus[c].tlb,
    {
        let s = choose|s: ShootdownProtocol::State| self.caches_from(st, s, reads);
        self.lemma_t4(st, s, reads);
    }

    /// When a call returns, the table that `runs` `st` also runs the state that `settle` gives, in
    /// which each CPU that protocol state `s` has inside the partition that `st` has it run is the
    /// protocol's: hv-spec allows that state then (`caches_settle`), and its invariant holds. Each
    /// such CPU meets hv-spec's invariant for its cache by the protocol's (`lemma_cpu_tlbs`), and
    /// the others keep theirs, among them a CPU that hv-spec took back to the root at its
    /// dispatch's park and that `s` still has inside the child, until its next enter. That gives
    /// `system_ok`'s running clause at a hold's end, for the settled CPUs' caches, whatever the
    /// hold's call and the other CPUs' protocol steps did to the generations and the history.
    pub proof fn lemma_settle(&self, st: State, s: ShootdownProtocol::State)
        requires
            self.runs(st),
            inv(st),
            protocol_ok(s),
            self.agrees(s),
            forall|c: CpuId| #[trigger] st.cpus.contains_key(c) ==> s.local.contains_key(c),
        ensures
            caches_settle(st, settle(st, s, self.history())),
            self.runs(settle(st, s, self.history())),
            inv(settle(st, s, self.history())),
            forall|c: CpuId| #[trigger]
                settle(st, s, self.history()).cpus.contains_key(c) && s.local[c].phase == (
                Phase::Inside { p: settle(st, s, self.history()).running(c).partition }) ==> {
                    let st2 = settle(st, s, self.history());
                    st2.cpus[c] == abs_cpu(s, self.history(), c, st2.cpus[c].mode)
                },
    {
        let h = self.history();
        let st2 = settle(st, s, h);
        let u = self.unrun(st);
        self.cpus.lemma_view();
        assert(st2.cpus.dom() =~= st.cpus.dom());
        // As in `lemma_t4`: between calls, no unmap or retirement is in progress, the protocol's
        // live identifiers are the partitions, and the history holds their address spaces.
        assert forall|p: nat| #[trigger] s.ops.contains_key(p) implies s.ops[p] is Live
            || s.ops[p] is Free by {
            assert(!self.cpus.pending(p));
        }
        assert forall|p: PartitionId| #[trigger]
            st2.partitions.contains_key(p) <==> s.ops.contains_key(p) && s.ops[p] is Live by {
            assert(u.partitions.contains_key(p) == st.partitions.contains_key(p));
            if s.ops.contains_key(p) && s.ops[p] is Live {
                assert(self.cpus.generation(p) is Some);
            }
        }
        assert forall|p: PartitionId| #[trigger] st2.partitions.contains_key(p) implies {
            &&& st2.partitions[p].ept_gen == s.gens[p]
            &&& h.contains_key((p, s.gens[p]))
            &&& h[(p, s.gens[p])] == st2.aspace(p)
        } by {
            assert(u.partitions.contains_key(p));
            self.lemma_covered(u, p, 0);
        }
        // Each CPU inside the partition that it runs meets hv-spec's invariant for its cache by
        // the protocol's, and the others keep `st`'s, which settling doesn't touch.
        lemma_inv_tlbs_cpus(st);
        assert forall|c: CpuId| #[trigger] st2.cpus.contains_key(c) implies cpu_tlbs_ok(st2, c) by {
            assert(st.cpus.contains_key(c));
            assert(st2.cpus[c].mode == st.cpus[c].mode);
            assert(st2.running(c) == st.running(c));
            if s.local[c].phase == (Phase::Inside { p: st.running(c).partition }) {
                lemma_cpu_tlbs(s, h, st2, c);
            } else {
                assert(st2.cpus[c] == st.cpus[c]);
                assert(cpu_tlbs_ok(st, c));
            }
        }
        lemma_inv_tlbs_cpus(st2);
        lemma_caches_settle_inv(st, st2);
        // Settling changes only the CPUs, which the table holds only by their identifiers.
        assert(st2.partitions == st.partitions);
        assert(self.unrun(st2).partitions =~= u.partitions);
        assert(self.unrun(st2) == State { cpus: st2.cpus, ..u });
        assert(self.represents(self.unrun(st2)));
        assert forall|c: CpuId| #[trigger]
            st2.cpus.contains_key(c) && s.local[c].phase == (Phase::Inside {
                p: st2.running(c).partition,
            }) implies st2.cpus[c] == abs_cpu(s, h, c, st2.cpus[c].mode) by {
            assert(st.cpus.contains_key(c));
            assert(st2.running(c) == st.running(c));
        }
    }
}

} // verus!
