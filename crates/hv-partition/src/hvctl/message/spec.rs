// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-ctl's message rule as hv-ctl.md gives it, and the IPIs that it sends as hv-spec's
//! `PhysicalIpi`s.
use vstd::prelude::*;

use super::*;
use hv_spec::intercepts::{IpiMode, PhysicalIpi};

verus! {

/// Whether hv accepts the format of a message with address `address` and data `data`:
/// - the address is 0000_0000_FEEx_xxxxh, in the compatibility format, in physical destination
///   mode, and with an 8-bit destination ID, without an extended one (bits 11:4 clear);
/// - the data names fixed or lowest-priority delivery (bits 10:8), edge triggering, and a vector
///   that a LAPIC accepts.
///
/// hv ignores the address's bits 1:0 and its redirection hint (bit 3), and the data's bits that a
/// fixed, edge-triggered message doesn't use.
pub open spec fn accepted(address: u64, data: u32) -> bool {
    &&& address >> 20 == ADDRESS_BASE
    &&& address & LOGICAL == 0
    &&& address & EXTENDED == 0
    &&& (data >> 8) & 7 <= 1
    &&& data & LEVEL == 0
    &&& data & 0xff >= MIN_VECTOR
}

/// The destination ID of a message with address `address`: bits 19:12.
pub open spec fn destination(address: u64) -> u32 {
    ((address >> 12) & 0xff) as u32
}

/// Whether one of the root's vCPUs, `cpus` by CPU index, has x2APIC ID `id`: the set that hv-vp's
/// ICR proofs name too.
pub open spec fn root_id(cpus: Seq<Option<u32>>, id: u32) -> bool {
    exists|i: int| 0 <= i < cpus.len() && cpus[i] == Some(id)
}

/// The IPI that hv sends for a message with address `address` and data `data`, given the root's
/// vCPUs `cpus`: a fixed IPI with the message's vector to the root vCPU that it names. A
/// lowest-priority message names one destination in physical destination mode, so it goes there
/// as a fixed IPI too. Destination FFh names the vCPU with x2APIC ID FFh, if there's one, and not
/// every CPU, as in xAPIC's physical mode: hv's IPI is an x2APIC one, whose only broadcast is
/// FFFF_FFFFh, so hv-ctl never broadcasts. hv sends nothing for a message whose format it
/// refuses, or whose destination isn't a root vCPU.
pub open spec fn ipi_for(address: u64, data: u32, cpus: Seq<Option<u32>>) -> Option<Ipi> {
    if accepted(address, data) && root_id(cpus, destination(address)) {
        Some(Ipi { destination: destination(address), vector: (data & 0xff) as u8 })
    } else {
        None
    }
}

/// The x2APIC IDs of the root's vCPUs, `cpus` by CPU index, as hv-spec's `ipi_confined` takes
/// them.
pub open spec fn root_set(cpus: Seq<Option<u32>>) -> spec_fn(nat) -> bool {
    |id: nat| id < 0x1_0000_0000 && root_id(cpus, id as u32)
}

/// hv-spec's account of the IPIs `ipis`: each a fixed IPI that reaches only its destination.
pub open spec fn physical(ipis: Seq<Ipi>) -> Seq<PhysicalIpi> {
    ipis.map_values(
        |i: Ipi|
            PhysicalIpi { mode: IpiMode::Fixed, reaches: |id: nat| id == i.destination as nat },
    )
}

/// The IPIs that hv sent among its deliveries `ds`, in order: the messages that it dropped sent
/// nothing.
pub open spec fn sent(ds: Seq<Option<Ipi>>) -> Seq<Ipi>
    decreases ds.len(),
{
    if ds.len() == 0 {
        Seq::empty()
    } else {
        let before = sent(ds.drop_last());
        match ds.last() {
            Some(i) => before.push(i),
            None => before,
        }
    }
}

} // verus!
