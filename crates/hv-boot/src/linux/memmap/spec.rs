// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The e820 region of each of the memory map's regions, and the map that `restrict` makes.

use vstd::prelude::*;

use crate::linux::e820::spec::has;
use crate::linux::e820::{Kind, Region};
use crate::linux::place::Span;
use crate::map::{FirmwareKind, Kind as MapKind};
use crate::regions;

verus! {

/// The e820 type of the memory-map kind `k`, as Linux's EFI stub maps the UEFI types.
pub open spec fn kind(k: MapKind) -> Kind {
    match k {
        MapKind::Ram => Kind::Ram,
        MapKind::Hv => Kind::Reserved,
        MapKind::Firmware(FirmwareKind::Reserved | FirmwareKind::Mmio) => Kind::Reserved,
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

/// A span of `own` holds the address `a`.
pub open spec fn owned(own: Seq<Span>, a: int) -> bool {
    exists|j: int| #![trigger own[j]] 0 <= j < own.len() && own[j].start <= a < own[j].end
}

/// The kind of the RAM at `a`, once narrowed to `own`: RAM if a span of `own` holds it, and
/// reserved otherwise.
pub open spec fn ram_kind(own: Seq<Span>, a: int) -> Kind {
    if owned(own, a) {
        Kind::Ram
    } else {
        Kind::Reserved
    }
}

/// The kind that the region `m` gives its address `a` once its RAM is narrowed to `own`.
pub open spec fn piece_kind(m: Region, own: Seq<Span>, a: int) -> Kind {
    if m.kind == Kind::Ram {
        ram_kind(own, a)
    } else {
        m.kind
    }
}

/// `map` with its RAM narrowed to `own` gives the address `a` the kind `k`: the kind that `map`
/// gives it, unless that's RAM, which stays RAM only where a span of `own` holds it and is
/// reserved elsewhere.
pub open spec fn restricted(map: Seq<Region>, own: Seq<Span>, a: int, k: Kind) -> bool {
    if has(map, a, Kind::Ram) {
        k == ram_kind(own, a)
    } else {
        has(map, a, k)
    }
}

} // verus!
