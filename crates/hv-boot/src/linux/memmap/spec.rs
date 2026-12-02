// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The e820 region of each of the memory map's regions.

use vstd::prelude::*;

use crate::linux::e820::{Kind, Region};
use crate::map::{FirmwareKind, Kind as MapKind};
use crate::regions;

verus! {

/// The e820 type of the memory-map kind `k`, as Linux's EFI stub maps the UEFI types.
pub open spec fn kind(k: MapKind) -> Kind {
    match k {
        MapKind::Ram => Kind::Ram,
        MapKind::Hv => Kind::Reserved,
        MapKind::Firmware(FirmwareKind::Reserved) => Kind::Reserved,
        MapKind::Firmware(FirmwareKind::AcpiReclaim) => Kind::Acpi,
        MapKind::Firmware(FirmwareKind::AcpiNvs) => Kind::Nvs,
        MapKind::Firmware(FirmwareKind::Unusable) => Kind::Unusable,
        MapKind::Firmware(FirmwareKind::Persistent) => Kind::Pmem,
        MapKind::Firmware(FirmwareKind::SoftReserved) => Kind::SoftReserved,
    }
}

/// The e820 region of `r`: its frames' bytes, in the e820 type of its kind.
pub open spec fn region(r: regions::Region) -> Region {
    Region {
        start: (r.start * 0x1000) as u64,
        end: ((r.start + r.pages) * 0x1000) as u64,
        kind: kind(r.kind),
    }
}

} // verus!
