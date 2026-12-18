// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why boot's record describes one of hv-spec's initial states.

use hv_smp::topology::proofs::lemma_one_root;
use hv_smp::topology::spec::runs_root_with;
use hv_spec::prim::*;
use hv_spec::state::{first_threads, hidden_pages};
use hv_spec::system::init;
use hv_spec::system::proofs::lemma_threads;
use vstd::prelude::*;

use super::Boot;
use crate::partition::fast_paths_at;
use crate::partition::proofs::lemma_fast_paths_platform;
use crate::partition::spec::{boot_platform, frame_of};
use crate::root::proofs::lemma_confines;

verus! {

/// Each CPU that runs guests is its core's first thread (`first_threads`): a CPU that comes before
/// it in hv's list and shares its core would run a root vCPU too, since the list has those first,
/// and two CPUs that run root vCPUs and may share a core are one (hv-smp's `lemma_one_root`), but
/// the list has each once.
proof fn lemma_first_threads(b: Boot)
    requires
        b.checked(),
        b.topology(),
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

/// The record's state is one of hv-spec's initial states where boot's checks passed and the CPUs'
/// x2APIC IDs number their cores as the SDM says, with the parameters that `Partitions::new`'s
/// refinement takes: the record's frames, cap, generations, CPUs, enterable states, frame of all
/// ones, ECAM frame, and hidden functions, and the fast paths at its TSC's frequency. Its CPUs are
/// those that hv runs on, which `o1`'s `lemma_system_base` takes as the shootdown protocol's.
pub proof fn lemma_state(b: Boot)
    requires
        b.checked(),
        b.topology(),
    ensures
        ({
            let s = b.state();
            &&& init(s)
            &&& s.frames == b.frames
            &&& s.platform.partition_cap == b.cap
            &&& s.last_gen == b.last
            &&& s.partitions[ROOT].ept_gen == b.root_gen
            &&& s.cpus.dom() == Set::<nat>::range(0, b.ids.len())
            &&& s.platform.fast_paths == fast_paths_at(b.tsc_hz as nat)
            &&& !s.platform.apic
            &&& s.platform.enterable == b.enterable
            &&& s.platform.ones == frame_of(b.ones)
            &&& s.platform.ecam == frame_of(b.ecam)
            &&& s.platform.root_intercepts.hidden == b.io.hidden@.map_values(|d: u16| d as nat)
            &&& forall|c: CpuId| #[trigger] s.cpus.contains_key(c) ==> c < b.ids.len()
        }),
{
    let s = b.state();
    let p = s.platform;
    lemma_first_threads(b);
    lemma_threads(p);
    lemma_confines(b.io, b.smi_cmd, b.s4bios_req, b.iommus, b.msrs);
    lemma_fast_paths_platform(p);
    assert(hidden_pages(p) == hidden_pages(boot_platform(b.ones, b.ecam, b.io.hidden@)));
    assert(s.partitions.dom() =~= set![ROOT]);
    assert(s.domains.dom() =~= set![ROOT_DOMAIN]);
    assert(s.partitions[ROOT].vps.dom() == s.cpus.dom());
    assert(init(s));
}

} // verus!
