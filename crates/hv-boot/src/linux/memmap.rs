// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's e820 map from the memory map: hv-early's region list (`crate::regions`), by byte
//! address, in the e820 types that Linux's EFI stub gives the same UEFI memory types
//! (`setup_e820` in `drivers/firmware/efi/libstub/x86-stub.c`).

use alloc::vec::Vec;
use vstd::prelude::*;

use super::e820::{Kind, Region};
#[cfg(verus_only)]
use crate::info::MAX_FRAMES;
use crate::map::{FirmwareKind, Kind as MapKind};
use crate::regions;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The e820 type of the memory-map kind `k`: RAM stays RAM, hv's memory is reserved, and the
/// firmware's memory keeps its class.
pub fn kind(k: MapKind) -> (r: Kind)
    ensures
        r == spec::kind(k),
{
    match k {
        MapKind::Ram => Kind::Ram,
        MapKind::Hv => Kind::Reserved,
        MapKind::Firmware(f) => match f {
            FirmwareKind::Reserved => Kind::Reserved,
            FirmwareKind::AcpiReclaim => Kind::Acpi,
            FirmwareKind::AcpiNvs => Kind::Nvs,
            FirmwareKind::Unusable => Kind::Unusable,
            FirmwareKind::Persistent => Kind::Pmem,
            FirmwareKind::SoftReserved => Kind::SoftReserved,
        },
    }
}

/// The e820 regions of `rs`, the memory map's regions sorted by address: one for each, with the
/// same memory, by byte address, and the e820 type of its kind. The regions lie below
/// [`crate::info::MAX_FRAMES`], as those of a memory map that `info::validate` accepted do, so
/// their byte addresses fit.
pub fn from_regions(rs: &[regions::Region]) -> (out: Vec<Region>)
    requires
        regions::spec::ordered(rs@, rs@.len() as int),
        forall|i: int|
            0 <= i < rs@.len() ==> #[trigger] rs@[i].pages > 0 && rs@[i].end() <= MAX_FRAMES,
    ensures
        out@.len() == rs@.len(),
        forall|i: int| 0 <= i < rs@.len() ==> #[trigger] out@[i] == spec::region(rs@[i]),
        super::e820::spec::sorted(out@),
{
    assert(MAX_FRAMES == 0x100_0000_0000) by (compute);
    let mut out: Vec<Region> = Vec::new();
    let mut i = 0;
    while i < rs.len()
        invariant
            i <= rs@.len(),
            out@.len() == i,
            MAX_FRAMES == 0x100_0000_0000,
            forall|t: int|
                0 <= t < rs@.len() ==> #[trigger] rs@[t].pages > 0 && rs@[t].end() <= MAX_FRAMES,
            forall|t: int| 0 <= t < i ==> #[trigger] out@[t] == spec::region(rs@[t]),
        decreases rs.len() - i,
    {
        let r = rs[i];
        assert(r.start + r.pages <= MAX_FRAMES);
        out.push(
            Region {
                start: r.start * 0x1000,
                end: (r.start + r.pages) * 0x1000,
                kind: kind(r.kind),
            },
        );
        i += 1;
    }
    proof {
        assert forall|t: int| 0 <= t < out@.len() implies #[trigger] out@[t].start
            < out@[t].end by {
            assert(out@[t] == spec::region(rs@[t]));
        }
        assert forall|a: int, b: int|
            #![trigger out@[a], out@[b]]
            0 <= a < b < out@.len() implies out@[a].end <= out@[b].start by {
            assert(out@[a] == spec::region(rs@[a]));
            assert(out@[b] == spec::region(rs@[b]));
            assert(rs@[a].end() <= rs@[b].start);
        }
    }
    out
}

} // verus!
