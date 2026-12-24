// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The machine's state at a hold of the partition table's lock, from the state of the hold's call.
//!
//! A call takes and leaves a state that the table refines: the table's own view, in which every
//! child's VP is idle, and so every CPU is in its root VP (`lemma_root_mode`). The machine's state is
//! that one with what the dispatches run and ran laid over it (`laid`). The root's VPs are the call's
//! state's. The table reads nothing of them but their run pages, so that state may have them as
//! DispatchVp's returns and their own runs have left them since the call.
//!
//! What the dispatches are is a premise, `Dispatches::ok`, that nothing proves yet (#3054). As far
//! as the children's VPs go, it's all that the first result below asks (`lemma_laid_ok`). So that
//! result proves the table's part of the machine's state, and takes the VPs' part as given: which VP
//! runs where, where its events come from, and what a dispatch changes of it.
//! - The table `runs` the machine's state, whose invariant holds (`lemma_laid`), as a hold's lemmas
//!   take the state at its end (`o1::hold::system`);
//! - the other CPUs' runs reach it from the call's, as T7 has them (`lemma_laid_runs`), so T4 and T7
//!   speak of the same state;
//! - the calls of the holds that aren't a VMCALL's change it as they change the call's: the root's
//!   MTRR write (`lemma_laid_retyped`), and a child's write of its pages' MSRs (`lemma_laid_page`).

use hv_spec::env::{caches_settle, runs_settle, shut_run, vps_run};
use hv_spec::exit::proofs::lemma_part_update;
use hv_spec::invariant::*;
use hv_spec::prim::*;
use hv_spec::state::{
    Cpu, CpuMode, Event, Flush, HypercallPage, Partition, RunState, State, Vp, pic_one,
};
use vstd::prelude::*;

use super::super::proofs::lemma_retyped_run;
use super::super::spec::*;
use super::super::*;
use super::ran;

verus! {

/// What the dispatches run and ran on the children's VPs at one moment, which the lock holder's view
/// of the VPs (`Vps::vps`) leaves out of hv-spec's state.
pub ghost struct Dispatches {
    /// Each child's VPs.
    pub vps: spec_fn(PartitionId) -> Map<VpIndex, Vp>,
    /// Each child's VPs that a remote flush marked, and that haven't entered since.
    pub stale: spec_fn(PartitionId) -> Set<VpIndex>,
    /// Each child's remote flushes that still wait.
    pub flushes: spec_fn(PartitionId) -> Map<VpIndex, Flush>,
    /// The VP that each CPU inside a child runs.
    pub on: Map<CpuId, VpRef>,
    /// For each of those CPUs, the length of the VMCALL that dispatched the VP.
    pub lens: spec_fn(CpuId) -> nat,
}

impl Dispatches {
    /// The dispatches are ones that can be laid over the children's VPs of `s`, a state that the
    /// table refines:
    /// - they change of a VP only what a dispatch changes (`ran`), and nothing of a child in setup;
    /// - each VP's pending events are ones that hv-spec allows: their sources reach the VP, and at
    ///   most one is its VMM's PIC's;
    /// - the VPs that run are those of `on`, each on the CPU that has it there.
    ///
    /// A child that has a VP running is finalized, since the VPs of one in setup are `s`'s, all idle.
    pub open spec fn ok(self, s: State) -> bool {
        &&& forall|p: PartitionId| #[trigger]
            s.partitions.contains_key(p) && p != ROOT ==> {
                &&& ran(s.partitions[p].vps, (self.vps)(p))
                &&& s.partitions[p].phase is Setup ==> (self.vps)(p) == s.partitions[p].vps
            }
        &&& forall|p: PartitionId, i: VpIndex|
            #![trigger (self.vps)(p)[i]]
            s.partitions.contains_key(p) && p != ROOT && (self.vps)(p).contains_key(i) ==> {
                let v = VpRef { partition: p, index: i };
                let vp = (self.vps)(p)[i];
                &&& pic_one(vp.events)
                &&& forall|e: Event| #[trigger]
                    vp.events.contains(e) ==> s.permitted_source(v, e.source)
                &&& vp.run is Running ==> self.on.contains_key(vp.run->cpu) && self.on[vp.run->cpu]
                    == v
            }
        &&& forall|c: CpuId| #[trigger]
            self.on.contains_key(c) ==> {
                let v = self.on[c];
                &&& s.cpus.contains_key(c)
                &&& s.is_child(v.partition)
                &&& (self.vps)(v.partition).contains_key(v.index)
                &&& (self.vps)(v.partition)[v.index].run == (RunState::Running { cpu: c })
            }
    }
}

/// hv-spec's state `s` with the dispatches `d` laid over it: each child's VPs, stale marks and
/// flushes are theirs, and each CPU of `d.on` is inside the VP that it runs. Such a CPU caches
/// nothing here, since what it caches is the shootdown protocol's to say (`settle`).
pub open spec fn laid(s: State, d: Dispatches) -> State {
    State {
        partitions: Map::new(
            s.partitions.dom(),
            |p: PartitionId|
                if p == ROOT {
                    s.partitions[p]
                } else {
                    Partition {
                        vps: (d.vps)(p),
                        stale: (d.stale)(p),
                        flushes: (d.flushes)(p),
                        ..s.partitions[p]
                    }
                },
        ),
        cpus: Map::new(
            s.cpus.dom(),
            |c: CpuId|
                if d.on.contains_key(c) {
                    Cpu {
                        mode: CpuMode::Child { vp: d.on[c], vmcall_len: (d.lens)(c) },
                        tlb: Set::empty(),
                        ..s.cpus[c]
                    }
                } else {
                    s.cpus[c]
                },
        ),
        ..s
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Every CPU is in its root VP in a state that the table refines, since the table's view keeps
    /// every child's VP idle.
    pub proof fn lemma_root_mode(&self, s: State)
        requires
            self.refines(s),
            inv(s),
        ensures
            forall|c: CpuId| #[trigger] s.cpus.contains_key(c) ==> s.cpus[c].mode is Root,
    {
        assert forall|c: CpuId| #[trigger]
            s.cpus.contains_key(c) implies s.cpus[c].mode is Root by {
            if s.cpus[c].mode is Child {
                let v = s.cpus[c].mode->vp;
                assert(self.live(v.partition));
                assert(s.partitions[v.partition] == self.child_view(v.partition));
                assert(self.vps.vps(v.partition)[v.index].run is Idle);
            }
        }
    }

    /// The table that refines `s`, the state of a hold's call, `runs` the machine's, `s` with the
    /// dispatches `d` laid over it, and hv-spec's invariant holds there. Each CPU runs the VP that
    /// `d` has on it, or its root VP.
    pub proof fn lemma_laid(&self, s: State, d: Dispatches)
        requires
            self.refines(s),
            inv(s),
            d.ok(s),
        ensures
            self.runs(laid(s, d)),
            inv(laid(s, d)),
            forall|c: CpuId| #[trigger]
                s.cpus.contains_key(c) ==> laid(s, d).running(c) == if d.on.contains_key(c) {
                    d.on[c]
                } else {
                    VpRef { partition: ROOT, index: c }
                },
    {
        let t = laid(s, d);
        let u = self.unrun(t);
        self.lemma_root_mode(s);
        assert(t.cpus.dom() =~= s.cpus.dom());
        assert(t.partitions.dom() =~= s.partitions.dom());
        assert forall|p: PartitionId| #[trigger] s.partitions.contains_key(p) implies {
            &&& t.partitions[p].vps.dom() == s.partitions[p].vps.dom()
            &&& u.partitions[p] == s.partitions[p]
        } by {
            if p != ROOT {
                assert(self.live(p));
                assert(s.partitions[p] == self.child_view(p));
            }
        }
        assert(u.partitions =~= s.partitions);
        assert(u == State { cpus: t.cpus, ..s });
        assert(self.represents(u));
        assert(self.runs(t));
        assert(inv_frames(t)) by {
            assert forall|v: VpRef, f: Frame|
                t.has_vp(v) && #[trigger] t.vp(v).run_page.contains(
                    f,
                ) implies t.frames.contains_key(f) && t.frames[f] is Root by {
                assert(s.has_vp(v));
                assert(t.vp(v).run_page == s.vp(v).run_page);
            }
        }
        assert(inv_children(t));
        assert(inv_vps(t)) by {
            assert forall|v: VpRef|
                #![trigger t.vp(v)]
                t.has_vp(v) && v.partition != ROOT && t.vp(v).run is Running implies {
                let c = t.vp(v).run->cpu;
                &&& t.cpus.contains_key(c)
                &&& t.cpus[c].mode is Child
                &&& t.cpus[c].mode->vp == v
            } by {
                assert(t.vp(v) == (d.vps)(v.partition)[v.index]);
                assert(d.on.contains_key(t.vp(v).run->cpu));
            }
        }
        assert(inv_interrupts(t)) by {
            assert forall|v: VpRef, e: Event|
                t.has_vp(v) && #[trigger] t.vp(v).events.contains(e) implies t.permitted_source(
                v,
                e.source,
            ) by {
                if v.partition == ROOT {
                    assert(s.vp(v).events.contains(e));
                } else {
                    assert(t.vp(v) == (d.vps)(v.partition)[v.index]);
                }
            }
        }
        assert(inv_pic(t)) by {
            reveal(pics_alone);
        }
        assert(inv_tlbs(t)) by {
            assert forall|c: CpuId, p: PartitionId|
                t.cpus.contains_key(c) implies #[trigger] t.cpus[c].flushed_gen(p)
                <= t.last_gen by {
                assert(t.cpus[c].flushed_gen(p) == s.cpus[c].flushed_gen(p));
            }
        }
    }

    /// `Dispatches::ok` is no more than what `lemma_laid` concludes: where the table `runs` the
    /// machine's state, and hv-spec's invariant holds there, the dispatches are `ok`, if they have
    /// only CPUs of `s`. So a step of hv-spec's that keeps `runs` keeps `ok` too, since it keeps the
    /// invariant.
    pub proof fn lemma_laid_ok(&self, s: State, d: Dispatches)
        requires
            self.refines(s),
            inv(s),
            forall|c: CpuId| #[trigger] d.on.contains_key(c) ==> s.cpus.contains_key(c),
            self.runs(laid(s, d)),
            inv(laid(s, d)),
        ensures
            d.ok(s),
    {
        let t = laid(s, d);
        self.lemma_root_mode(s);
        reveal(pics_alone);
        assert forall|p: PartitionId| #[trigger] s.partitions.contains_key(p) && p != ROOT implies {
            &&& ran(s.partitions[p].vps, (d.vps)(p))
            &&& s.partitions[p].phase is Setup ==> (d.vps)(p) == s.partitions[p].vps
        } by {
            assert(self.live(p));
            assert(t.partitions.contains_key(p));
        }
        assert forall|p: PartitionId, i: VpIndex|
            #![trigger (d.vps)(p)[i]]
            s.partitions.contains_key(p) && p != ROOT && (d.vps)(p).contains_key(i) implies {
            let v = VpRef { partition: p, index: i };
            let vp = (d.vps)(p)[i];
            &&& pic_one(vp.events)
            &&& forall|e: Event| #[trigger]
                vp.events.contains(e) ==> s.permitted_source(v, e.source)
            &&& vp.run is Running ==> d.on.contains_key(vp.run->cpu) && d.on[vp.run->cpu] == v
        } by {
            assert(t.partitions[p].vps[i] == (d.vps)(p)[i]);
            assert(t.vp(VpRef { partition: p, index: i }) == (d.vps)(p)[i]);
        }
        assert forall|c: CpuId| #[trigger] d.on.contains_key(c) implies {
            let v = d.on[c];
            &&& s.is_child(v.partition)
            &&& (d.vps)(v.partition).contains_key(v.index)
            &&& (d.vps)(v.partition)[v.index].run == (RunState::Running { cpu: c })
        } by {
            assert(t.cpus.contains_key(c));
        }
    }

    /// The machine's state is one that the other CPUs' runs reach from `s`, the state of a call by
    /// CPU `cpu`, as T7 has them (`runs_settle`), where `cpu` runs no child, as in a VMCALL, and a VP
    /// that shut down stays as hv-spec keeps it (`shut_run`). T7's runs leave no stale mark and no
    /// flush that waits (`vps_run`), so the dispatches here have none either (#2820).
    pub proof fn lemma_laid_runs(&self, s: State, d: Dispatches, cpu: CpuId)
        requires
            self.refines(s),
            inv(s),
            d.ok(s),
            !d.on.contains_key(cpu),
            forall|p: PartitionId| #[trigger]
                s.partitions.contains_key(p) && p != ROOT ==> (d.stale)(p).is_empty() && (
                d.flushes)(p).dom().is_empty(),
            forall|p: PartitionId, i: VpIndex|
                #![trigger (d.vps)(p)[i]]
                s.partitions.contains_key(p) && p != ROOT && (d.vps)(p).contains_key(i)
                    && s.partitions[p].vps[i].activity is Shutdown ==> shut_run(
                    s.partitions[p].apic,
                    s.partitions[p].vps[i],
                    (d.vps)(p)[i],
                ),
        ensures
            runs_settle(s, laid(s, d), cpu),
    {
        let t = laid(s, d);
        self.lemma_laid(s, d);
        self.lemma_root_mode(s);
        assert(t.partitions.dom() =~= s.partitions.dom());
        assert(t.cpus.dom() =~= s.cpus.dom());
        assert forall|p: PartitionId|
            #![trigger t.partitions[p]]
            t.partitions.contains_key(p) implies vps_run(s.partitions[p], t.partitions[p]) by {
            if p != ROOT {
                assert(self.live(p));
                assert(s.partitions[p] == self.child_view(p));
                assert((d.stale)(p) =~= s.partitions[p].stale);
                assert((d.flushes)(p) =~= s.partitions[p].flushes);
                assert(ran(s.partitions[p].vps, (d.vps)(p)));
            }
        }
    }

    /// The root's MTRR write, whose call leaves the table that refines `retyped(s)`, leaves the
    /// machine as its two `Invalidate` steps leave the machine's state from before, once the CPUs'
    /// caches settle, as hv-spec lets them when a call returns (`caches_settle`).
    pub proof fn lemma_laid_retyped(&self, s: State, d: Dispatches)
        requires
            self.refines(retyped(s)),
            inv(s),
            d.ok(s),
        ensures
            caches_settle(retyped(laid(s, d)), laid(retyped(s), d)),
    {
        let t = laid(retyped(s), d);
        let w = retyped(laid(s, d));
        lemma_retyped_run(s);
        assert(d.ok(retyped(s)));
        self.lemma_laid(retyped(s), d);
        assert(t.partitions =~= w.partitions);
        assert(t.cpus.dom() =~= w.cpus.dom());
    }
}

/// A child's write of its hypercall page's MSRs, or of its reference TSC page's
/// (`Partitions::write_page_msr`), changes the machine's state as it changes `s`, the call's, and
/// keeps hv-spec's invariant. The registers of the VP that wrote are its run's.
pub proof fn lemma_laid_page(s: State, d: Dispatches, p: PartitionId, page: HypercallPage)
    requires
        inv(s),
        s.is_child(p),
    ensures
        inv(s.with_partition(p, Partition { hypercall_page: page, ..s.partitions[p] })),
        laid(s.with_partition(p, Partition { hypercall_page: page, ..s.partitions[p] }), d) == laid(
            s,
            d,
        ).with_partition(p, Partition { hypercall_page: page, ..laid(s, d).partitions[p] }),
{
    let part = Partition { hypercall_page: page, ..s.partitions[p] };
    let t = s.with_partition(p, part);
    lemma_part_update(s, p, part);
    assert(laid(t, d).partitions =~= laid(s, d).with_partition(
        p,
        Partition { hypercall_page: page, ..laid(s, d).partitions[p] },
    ).partitions);
    assert(laid(t, d).cpus =~= laid(s, d).cpus);
}

/// `Dispatches::ok` leaves room for a CPU inside a child: CPU `c` can run any one VP `v` of a
/// finalized child, with everything else as in `s`, where every child's VP is idle.
pub proof fn lemma_one_runs(s: State, v: VpRef, c: CpuId)
    requires
        inv(s),
        s.is_child(v.partition),
        s.partitions[v.partition].phase is Finalized,
        s.has_vp(v),
        s.cpus.contains_key(c),
        forall|w: VpRef|
            #![trigger s.vp(w)]
            s.has_vp(w) && w.partition != ROOT ==> s.vp(w).run is Idle,
    ensures
        exists|d: Dispatches| #[trigger]
            d.ok(s) && d.on == Map::<CpuId, VpRef>::empty().insert(c, v),
{
    reveal(pics_alone);
    let ran_v = Vp { run: RunState::Running { cpu: c }, ..s.vp(v) };
    let d = Dispatches {
        vps: |p: PartitionId|
            if p == v.partition {
                s.partitions[p].vps.insert(v.index, ran_v)
            } else {
                s.partitions[p].vps
            },
        stale: |p: PartitionId| Set::empty(),
        flushes: |p: PartitionId| Map::empty(),
        on: Map::empty().insert(c, v),
        lens: |c: CpuId| 3,
    };
    assert((d.vps)(v.partition).dom() =~= s.partitions[v.partition].vps.dom());
    assert forall|p: PartitionId, i: VpIndex|
        #![trigger (d.vps)(p)[i]]
        s.partitions.contains_key(p) && p != ROOT && (d.vps)(p).contains_key(i) implies {
        let w = VpRef { partition: p, index: i };
        let vp = (d.vps)(p)[i];
        &&& pic_one(vp.events)
        &&& forall|e: Event| #[trigger] vp.events.contains(e) ==> s.permitted_source(w, e.source)
        &&& vp.run is Running ==> d.on.contains_key(vp.run->cpu) && d.on[vp.run->cpu] == w
    } by {
        let w = VpRef { partition: p, index: i };
        assert(s.has_vp(w));
        assert((d.vps)(p)[i].events == s.vp(w).events);
        assert(s.vp(w).run is Idle);
    }
    assert(d.ok(s));
}

} // verus!
