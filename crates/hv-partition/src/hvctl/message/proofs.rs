// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the message rule guarantees: each IPI that it gives is a fixed IPI to a root vCPU, with
//! a vector from 16 to 255, so hv-ctl's IPIs meet T3's `ipi_confined`.
use vstd::prelude::*;

use super::spec::*;
use super::*;
use hv_spec::intercepts::ipi_confined;

verus! {

/// The IPI that hv sends for a message goes to a root vCPU, with the message's vector, which is
/// from 16 to 255.
pub proof fn lemma_ipi(address: u64, data: u32, cpus: Seq<Option<u32>>)
    requires
        ipi_for(address, data, cpus) is Some,
    ensures
        root_id(cpus, ipi_for(address, data, cpus)->0.destination),
        ipi_for(address, data, cpus)->0.vector as u32 == data & 0xff,
        ipi_for(address, data, cpus)->0.vector as u32 >= MIN_VECTOR,
{
    assert(data & 0xff <= 0xff) by (bit_vector);
}

/// IPIs to root vCPUs meet hv-spec's `ipi_confined`, which T3 requires of every IPI that hv sends
/// for the root: none is an INIT or a SIPI, and each reaches only the root's vCPUs.
pub proof fn lemma_confined(ipis: Seq<Ipi>, cpus: Seq<Option<u32>>)
    requires
        forall|k: int| 0 <= k < ipis.len() ==> root_id(cpus, #[trigger] ipis[k].destination),
    ensures
        ipi_confined(physical(ipis), root_set(cpus)),
{
    let sends = physical(ipis);
    assert forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() implies !(sends[k].mode is Init)
        && !(sends[k].mode is StartUp) && (forall|id: nat| #[trigger]
        (sends[k].reaches)(id) ==> (root_set(cpus))(id)) by {
        assert(root_id(cpus, ipis[k].destination));
        assert forall|id: nat| #[trigger] (sends[k].reaches)(id) implies (root_set(cpus))(id) by {
            assert(id == ipis[k].destination as nat);
        }
    }
}

} // verus!
