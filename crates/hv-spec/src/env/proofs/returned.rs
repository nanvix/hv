// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Other CPUs' runs across the root's return from its VMCALL: the return writes only the calling
//! root VP's registers, which the runs keep, so they relate the two returns as they relate the
//! states before them, as T7's last step has them (`theorems::t7_hypercall_correctness`).
use vstd::prelude::*;

use crate::env::proofs::lemma_runs_settle_refl;
use crate::env::{runs_settle, vps_run};
use crate::hypercall::proofs::lemma_returned;
use crate::hypercall::{Outcome, returned};
use crate::invariant::{inv, inv_root};
use crate::prim::*;
use crate::state::*;

verus! {

/// `b` is `a`, or `a` once other CPUs have run while CPU `cpu`'s root VP is in its VMCALL, and the
/// root's return from `a` keeps the invariant: then other CPUs' runs reach the return from `b` from
/// the return from `a` (`hypercall::returned`). Both returns write the same registers of the
/// root VP, the ones that the runs keep (`env::vp_kept`), and nothing else.
pub proof fn lemma_runs_returned(a: State, b: State, cpu: CpuId, outcome: Outcome, len: nat)
    requires
        inv(returned(a, cpu, outcome, len)),
        a == b || runs_settle(a, b, cpu),
    ensures
        runs_settle(returned(a, cpu, outcome, len), returned(b, cpu, outcome, len), cpu),
{
    let r = VpRef { partition: ROOT, index: cpu };
    let (ra, rb) = (returned(a, cpu, outcome, len), returned(b, cpu, outcome, len));
    if a == b {
        lemma_runs_settle_refl(ra, cpu);
    } else {
        // The return adds no root VP, so `cpu` is one of `a`'s CPUs.
        assert(inv_root(ra));
        assert(ra.partitions[ROOT].vps.contains_key(cpu));
        assert(a.cpus.contains_key(cpu));
        lemma_returned(b, cpu, outcome, len);
        assert(inv_root(b));
        assert(b.partitions[ROOT].vps.contains_key(cpu));
        assert(vps_run(a.partitions[ROOT], b.partitions[ROOT]));
        assert(b.vp(r).regs == a.vp(r).regs);
        assert(ra.partitions[ROOT].vps.dom() =~= rb.partitions[ROOT].vps.dom());
        assert forall|p: PartitionId|
            #![trigger rb.partitions[p]]
            rb.partitions.contains_key(p) implies vps_run(ra.partitions[p], rb.partitions[p]) by {
            if p != ROOT {
                assert(vps_run(a.partitions[p], b.partitions[p]));
            } else {
                let (x, y) = (ra.partitions[ROOT], rb.partitions[ROOT]);
                assert forall|i: VpIndex|
                    #![trigger y.vps[i]]
                    y.vps.contains_key(i) implies y.vps[i] == Vp {
                    run: y.vps[i].run,
                    regs: y.vps[i].regs,
                    activity: y.vps[i].activity,
                    events: y.vps[i].events,
                    window: y.vps[i].window,
                    ..x.vps[i]
                } by {
                    assert(b.partitions[ROOT].vps.contains_key(i));
                }
            }
        }
        assert(ra.running(cpu) == a.running(cpu));
    }
}

} // verus!
