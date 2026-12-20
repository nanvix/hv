// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Other CPUs' runs, reversed: where they changed only the VPs that CPUs other than the caller's
//! run, from a view that keeps the invariant (`runs_lag`), the state that they reached is the view
//! once other CPUs have run too, as T7's last step has them (`theorems::t7_hypercall_correctness`).
use vstd::prelude::*;

use crate::env::{runs_lag, runs_settle, shut_run, vps_run};
use crate::invariant::{inv_root, inv_vps};
use crate::prim::*;
use crate::state::*;

verus! {

/// The runs that `runs_lag` gives reverse: `view` is `actual` once the other CPUs have run too.
/// Only VPs that CPUs other than `cpu` run in `actual` changed, so no idle VP did, and neither did
/// `cpu`'s root VP nor the VP that `cpu` runs, which run on `cpu` (`inv_root`, `inv_vps`). The view
/// keeps the invariant.
pub proof fn lemma_runs_lag(view: State, actual: State, cpu: CpuId)
    requires
        runs_lag(view, actual, cpu),
    ensures
        runs_settle(actual, view, cpu),
{
    reveal(runs_lag);
    assert forall|p: PartitionId|
        #![trigger view.partitions[p]]
        view.partitions.contains_key(p) implies vps_run(
        actual.partitions[p],
        view.partitions[p],
    ) by {
        assert(vps_run(view.partitions[p], actual.partitions[p]));
        lemma_vps_run_back(view.partitions[p], actual.partitions[p]);
    }
    if actual.cpus.contains_key(cpu) {
        let r = VpRef { partition: ROOT, index: cpu };
        assert(inv_root(actual));
        assert(actual.partitions[ROOT].vps.contains_key(cpu));
        assert(actual.vp(r) == view.vp(r));
        if actual.cpus[cpu].mode is Child {
            let w = actual.running(cpu);
            assert(inv_vps(actual));
            assert(actual.vp(w) == view.vp(w));
        }
    }
}

/// Partition `b` is `a` once the other CPUs have run (`vps_run`), and only VPs that run in `b`
/// changed: then `a` is `b` once they have run too. No idle VP changed, so neither did one that a
/// triple fault shut down, and the other fields' equalities hold both ways, the MSR policy, which
/// says whether hv keeps the partition's pages, among them.
proof fn lemma_vps_run_back(a: Partition, b: Partition)
    requires
        vps_run(a, b),
        forall|i: VpIndex|
            #![trigger b.vps[i]]
            b.vps.contains_key(i) && b.vps[i] != a.vps[i] ==> !(b.vps[i].run is Idle),
    ensures
        vps_run(b, a),
{
    assert(a.policy == b.policy);
    assert forall|i: VpIndex| #![trigger a.vps[i]] a.vps.contains_key(i) implies a.vps[i] == Vp {
        run: a.vps[i].run,
        regs: a.vps[i].regs,
        activity: a.vps[i].activity,
        events: a.vps[i].events,
        window: a.vps[i].window,
        ..b.vps[i]
    } by {
        assert(b.vps.contains_key(i));
    }
    assert forall|i: VpIndex|
        #![trigger a.vps[i]]
        a.vps.contains_key(i) && b.vps[i].run is Idle
            && b.vps[i].activity is Shutdown implies shut_run(b.apic, b.vps[i], a.vps[i]) by {
        assert(b.vps.contains_key(i));
        assert(b.vps[i] == a.vps[i]);
    }
}

} // verus!
