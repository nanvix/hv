// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why boot's record describes one of hv-spec's initial states.

use hv_smp::topology::proofs::lemma_one_root;
use hv_smp::topology::spec::runs_root_with;
use hv_spec::invariant::threads;
use hv_spec::prim::*;
use hv_spec::state::{Platform, first_threads, hidden_pages};
use hv_spec::system::init;
use hv_spec::system::proofs::lemma_threads;
use vstd::prelude::*;

use super::Boot;
use crate::partition::proofs::lemma_fast_paths_platform;
use crate::partition::spec::boot_platform;
use crate::root::proofs::lemma_confines;

verus! {

/// With SMT off, each CPU that runs guests is its core's first thread (`first_threads`): a CPU
/// that comes before it in hv's list and shares its core would run a root vCPU too, since the list
/// has those first, and two CPUs that run root vCPUs and may share a core are one (hv-smp's
/// `lemma_one_root`), but the list has each once.
proof fn lemma_first_threads(b: Boot)
    requires
        b.checked(),
        b.topology(),
        !b.smt,
    ensures
        b.guest_cpus.subset_of(first_threads(b.cores)),
{
    assert forall|c: CpuId| #[trigger] b.guest_cpus.contains(c) implies first_threads(
        b.cores,
    ).contains(c) by {
        assert forall|d: CpuId| #[trigger]
            b.cores.contains_key(d) && b.cores[d] == b.cores[c] implies c <= d by {
            if d < c {
                let (x, y) = (b.ids[d as int], b.ids[c as int]);
                assert(runs_root_with(y, b.bsp, b.thread_bits));
                assert(runs_root_with(x, b.bsp, b.thread_bits));
                lemma_one_root(x, y, b.bsp, b.thread_bits);
            }
        }
    }
}

/// With SMT on, the platform meets `threads` whichever CPUs run guests: its clause about threads of
/// one core applies only with SMT off, and the CPUs that run children are among those that run
/// guests.
proof fn lemma_threads_smt(p: Platform)
    requires
        p.smt,
        p.child_cpus.subset_of(p.guest_cpus),
    ensures
        threads(p),
{
    reveal(threads);
}

/// The record's state is one of hv-spec's initial states where boot's checks passed, the CPUs'
/// x2APIC IDs number their cores as the SDM says, and only CPUs that run guests have root vCPUs in
/// the record (`recorded`), with the parameters that `Partitions::new`'s refinement takes
/// (`starts`). Its CPUs are those that hv runs on, which `o1`'s `lemma_system_base` takes as the
/// shootdown protocol's. With SMT off, the CPUs that run guests are their cores' first threads
/// (`lemma_first_threads`), and with SMT on, any may be.
pub proof fn lemma_state(b: Boot)
    requires
        b.checked(),
        b.topology(),
        b.recorded(),
    ensures
        init(b.state()),
        b.starts(b.state()),
        forall|c: CpuId| #[trigger] b.state().cpus.contains_key(c) ==> c < b.ids.len(),
{
    let s = b.state();
    let p = s.platform;
    if b.smt {
        lemma_threads_smt(p);
    } else {
        lemma_first_threads(b);
        lemma_threads(p);
    }
    lemma_confines(b.io, b.pm1s, b.smi_cmd, b.s4bios_req, b.iommus, b.msrs);
    lemma_fast_paths_platform(p);
    assert(hidden_pages(p) == hidden_pages(boot_platform(b.ones, b.ecam, b.io.hidden@)));
    assert(s.partitions.dom() =~= set![ROOT]);
    assert(s.domains.dom() =~= set![ROOT_DOMAIN]);
    assert(s.partitions[ROOT].vps.dom() == s.cpus.dom());
    assert(init(s));
}

} // verus!
