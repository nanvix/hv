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

/// If each IPI among hv's deliveries `ds` goes to a root vCPU, the IPIs that hv sent meet hv-spec's
/// `ipi_confined`, as `lemma_confined` gives.
pub proof fn lemma_sent(ds: Seq<Option<Ipi>>, cpus: Seq<Option<u32>>)
    requires
        forall|j: int|
            0 <= j < ds.len() ==> (#[trigger] ds[j] matches Some(i) ==> root_id(
                cpus,
                i.destination,
            )),
    ensures
        forall|k: int|
            0 <= k < sent(ds).len() ==> root_id(cpus, #[trigger] sent(ds)[k].destination),
        ipi_confined(physical(sent(ds)), root_set(cpus)),
    decreases ds.len(),
{
    if ds.len() > 0 {
        let rest = ds.drop_last();
        assert forall|j: int| 0 <= j < rest.len() implies (#[trigger] rest[j] matches Some(i)
            ==> root_id(cpus, i.destination)) by {
            assert(rest[j] == ds[j]);
        }
        lemma_sent(rest, cpus);
        assert(ds.last() == ds[ds.len() - 1]);
        assert forall|k: int| 0 <= k < sent(ds).len() implies root_id(
            cpus,
            #[trigger] sent(ds)[k].destination,
        ) by {
            if k < sent(rest).len() {
                assert(sent(ds)[k] == sent(rest)[k]);
            }
        }
    }
    lemma_confined(sent(ds), cpus);
}

} // verus!
