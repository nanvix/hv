// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Invalidation descriptors (§6.5.2): the commands that hv submits to a unit's invalidation
//! queue. hv invalidates the context-cache globally, the IOTLB globally or for one domain, always
//! with both drain hints, and waits for completion through a status write.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A 128-bit invalidation descriptor: its low and high 64 bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Descriptor {
    pub lo: u64,
    pub hi: u64,
}

/// A global context-cache invalidation (§6.5.2.1): type 1, G = 01b.
pub fn context_global() -> (d: Descriptor)
    ensures
        spec::decode(d) == Some(spec::Desc::Context(spec::ContextInvalidation::Global)),
{
    Descriptor { lo: 0x11, hi: 0 }
}

/// A global IOTLB invalidation that drains reads and writes (§6.5.2.3): type 2, G = 01b, DW,
/// and DR.
pub fn iotlb_global() -> (d: Descriptor)
    ensures
        spec::decode(d) == Some(
            spec::Desc::Iotlb(spec::IotlbInvalidation::Global, spec::drain_all()),
        ),
{
    proof {
        proofs::lemma_global_fields();
    }
    Descriptor { lo: 0xd2, hi: 0 }
}

/// An IOTLB invalidation of domain `did` that drains reads and writes (§6.5.2.3): type 2, G =
/// 10b, DW, DR, and the domain ID in bits 31:16.
pub fn iotlb_domain(did: u64) -> (d: Descriptor)
    requires
        did < 0x1_0000,
    ensures
        spec::decode(d) == Some(
            spec::Desc::Iotlb(spec::IotlbInvalidation::Domain { did }, spec::drain_all()),
        ),
{
    let lo = (did << 16u64) | 0xe2;
    proof {
        proofs::lemma_domain_fields(lo, did);
    }
    Descriptor { lo, hi: 0 }
}

/// An invalidation wait that writes `data` to the 4-byte-aligned address `addr` once the
/// descriptors before it complete (§6.5.2.8): type 5 and SW, without an interrupt.
pub fn wait(addr: u64, data: u32) -> (d: Descriptor)
    requires
        addr & 3 == 0,
    ensures
        spec::decode(d) == Some(spec::Desc::Wait { addr, data }),
{
    let lo = ((data as u64) << 32u64) | 0x25;
    proof {
        proofs::lemma_wait_fields(lo, data);
    }
    Descriptor { lo, hi: addr }
}

} // verus!
