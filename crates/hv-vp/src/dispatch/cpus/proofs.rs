// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The model's CPUs that can run children are those on which the glue's checks pass.

use hv_partition::partition::boot::Boot;
use hv_spec::hypercall::{Call, unavailable};
use hv_spec::prim::CpuId;
use hv_spec::state::State;
use vstd::prelude::*;

use super::Enumerations;

verus! {

/// Where boot's record takes its CPUs that can run children from enumerations `e`, the model's
/// CPUs that can run children are exactly those that run guests and on which the glue's checks
/// pass, in the record's platform and its state's.
pub proof fn lemma_child_cpus<X>(b: Boot, e: Enumerations<X>)
    requires
        e.of(b),
    ensures
        b.state().platform == b.platform(),
        forall|c: CpuId| #[trigger]
            b.platform().child_cpus.contains(c) <==> b.guest_cpus.contains(c) && e.passes(c),
{
}

/// The boot CPU passes the glue's checks exactly where it has both enumerations and isn't below
/// v0's floor for AMD's CPUs.
pub proof fn lemma_boot_cpu<X>(e: Enumerations<X>)
    ensures
        e.passes(e.boot) <==> e.mitigations.contains_key(e.boot) && e.xsave.contains_key(e.boot)
            && !e.mitigations[e.boot].below_floor(),
{
}

/// The model refuses DispatchVp on a CPU `cpu` that runs guests, for a finalized child's VP within
/// the VP cap, with FEATURE_UNAVAILABLE (`hypercall::unavailable`), exactly where one of the
/// glue's checks fails there, in any state with boot's platform, where boot's record takes its
/// CPUs that can run children from enumerations `e`.
pub proof fn lemma_unavailable<X>(
    s: State,
    b: Boot,
    e: Enumerations<X>,
    cpu: CpuId,
    call: Call,
    code: nat,
)
    requires
        e.of(b),
        s.platform == b.platform(),
        b.guest_cpus.contains(cpu),
        call matches Call::DispatchVp { vp, .. } && s.is_child(vp.partition)
            && s.partitions[vp.partition].phase is Finalized && vp.index
            < hv_spec::hypercall::vp::max_vps(),
        hv_spec::abi::explain::is(code, hv_abi_verus::hypercall::status::FEATURE_UNAVAILABLE),
    ensures
        unavailable(s, cpu, call, code) <==> !e.passes(cpu),
{
    reveal(unavailable);
    lemma_child_cpus(b, e);
}

} // verus!
