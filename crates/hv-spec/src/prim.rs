// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The model's primitive vocabulary: identifiers, frame numbers, and access rights.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod spec;

verus! {

/// A partition. `ROOT` is the root partition; every other partition is a child.
pub type PartitionId = nat;

/// The root partition.
pub spec const ROOT: PartitionId = 0;

/// A VP's index within its partition. Root VP `i` is bound to CPU `i` (§4.2).
pub type VpIndex = nat;

/// A physical CPU.
pub type CpuId = nat;

/// A host frame: a host-physical address divided by the 4 KiB page size.
pub type Frame = nat;

/// A guest frame: a guest-physical address divided by the 4 KiB page size. Device domains use
/// the same numbering, since a device's DMA addresses are guest-physical addresses of the
/// partition that owns the device.
pub type Gfn = nat;

/// The frames of a large page: 2 MiB in 4 KiB frames, which one EPT leaf maps.
pub spec const LARGE_PAGE_FRAMES: nat = 512;

/// A PCI requester: the identity of a DMA or interrupt source at the IOMMU.
pub type DeviceId = nat;

/// A device domain: one second-level translation of the IOMMU.
pub type DomainId = nat;

/// The root's identity device domain (§4.2).
pub spec const ROOT_DOMAIN: DomainId = 0;

/// A component of a VP's architectural state: a general, segment, control, or debug register,
/// an MSR, an XSAVE component, or a virtual-APIC register. The ABI names them.
pub type RegId = nat;

/// A VP's architectural state. Components absent from the map hold their reset values.
pub type Regs = Map<RegId, int>;

/// A VP: its partition and its index there.
pub struct VpRef {
    pub partition: PartitionId,
    pub index: VpIndex,
}

/// The access rights of a translation.
pub struct Perms {
    pub read: bool,
    pub write: bool,
    pub execute: bool,
}

/// A translation of one page to a host frame.
pub struct Mapping {
    pub frame: Frame,
    pub perms: Perms,
}

} // verus!
