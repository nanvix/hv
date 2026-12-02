// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's e820 map from the memory map: hv-early's region list (`crate::regions`), by byte
//! address, in the e820 types that Linux's EFI stub gives the same UEFI memory types
//! (`setup_e820` in `drivers/firmware/efi/libstub/x86-stub.c`), with its RAM narrowed to the
//! memory that the root owns.

use alloc::vec::Vec;
use vstd::prelude::*;

use super::e820::{Kind, Region};
use super::place::Span;
#[cfg(verus_only)]
use crate::info::MAX_FRAMES;
use crate::map::{FirmwareKind, Kind as MapKind};
use crate::regions;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
#[cfg(verus_only)]
use super::e820::spec::{has, sorted};
#[cfg(verus_only)]
use super::layout::spec::ascending;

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

/// The first span of `own` that ends past `at`, or `own.len()` if none does.
fn first_past(own: &[Span], at: u64) -> (j: usize)
    ensures
        j <= own@.len(),
        forall|t: int| 0 <= t < j ==> #[trigger] own@[t].end <= at,
        j < own@.len() ==> own@[j as int].end > at,
{
    let mut j = 0;
    while j < own.len() && own[j].end <= at
        invariant
            j <= own@.len(),
            forall|t: int| 0 <= t < j ==> #[trigger] own@[t].end <= at,
        decreases own.len() - j,
    {
        j += 1;
    }
    j
}

/// The pieces of the RAM region `m`, in order: RAM where a span of `own` holds the memory, and
/// reserved where none does.
fn split(m: Region, own: &[Span]) -> (pieces: Vec<Region>)
    requires
        m.start < m.end,
        ascending(own@),
        forall|j: int| 0 <= j < own@.len() ==> #[trigger] own@[j].start < own@[j].end,
    ensures
        sorted(pieces@),
        forall|t: int|
            #![trigger pieces@[t]]
            0 <= t < pieces@.len() ==> m.start <= pieces@[t].start && pieces@[t].end <= m.end,
        forall|a: int, k: Kind|
            #![trigger has(pieces@, a, k)]
            m.start <= a < m.end ==> (has(pieces@, a, k) == (k == spec::ram_kind(own@, a))),
{
    let mut pieces: Vec<Region> = Vec::new();
    let mut cursor = m.start;
    while cursor < m.end
        invariant
            m.start <= cursor <= m.end,
            ascending(own@),
            forall|j: int| 0 <= j < own@.len() ==> #[trigger] own@[j].start < own@[j].end,
            sorted(pieces@),
            forall|t: int|
                #![trigger pieces@[t]]
                0 <= t < pieces@.len() ==> m.start <= pieces@[t].start && pieces@[t].end <= cursor,
            forall|a: int, k: Kind|
                #![trigger has(pieces@, a, k)]
                m.start <= a < cursor ==> (has(pieces@, a, k) == (k == spec::ram_kind(own@, a))),
        decreases m.end - cursor,
    {
        let j = first_past(own, cursor);
        let ram = j < own.len() && own[j].start <= cursor;
        let end = if ram {
            if own[j].end < m.end {
                own[j].end
            } else {
                m.end
            }
        } else if j < own.len() && own[j].start < m.end {
            own[j].start
        } else {
            m.end
        };
        let piece = Region {
            start: cursor,
            end,
            kind: if ram {
                Kind::Ram
            } else {
                Kind::Reserved
            },
        };
        proof {
            proofs::lemma_piece(own@, j as int, cursor as int, end as int, ram);
            proofs::lemma_sorted_push(pieces@, piece);
            assert forall|a: int, k: Kind|
                #![trigger has(pieces@.push(piece), a, k)]
                m.start <= a < end implies (has(pieces@.push(piece), a, k) == (k == spec::ram_kind(
                own@,
                a,
            ))) by {
                proofs::lemma_push(pieces@, piece, a, k);
                if a >= cursor {
                    proofs::lemma_before(pieces@, cursor as int, a, k);
                }
            }
        }
        pieces.push(piece);
        cursor = end;
    }
    pieces
}

/// The map `map` with its RAM narrowed to `own`, the memory that the root owns: RAM that no span
/// of `own` holds becomes reserved, and everything else stays as it is. The result is sorted, but
/// its neighbors may touch with the same kind, which `e820::build` merges.
pub fn restrict(map: &[Region], own: &[Span]) -> (out: Vec<Region>)
    requires
        sorted(map@),
        ascending(own@),
        forall|j: int| 0 <= j < own@.len() ==> #[trigger] own@[j].start < own@[j].end,
    ensures
        sorted(out@),
        forall|a: int, k: Kind|
            #![trigger has(out@, a, k)]
            has(out@, a, k) == spec::restricted(map@, own@, a, k),
{
    let mut out: Vec<Region> = Vec::new();
    let mut i = 0;
    while i < map.len()
        invariant
            i <= map@.len(),
            sorted(map@),
            ascending(own@),
            forall|j: int| 0 <= j < own@.len() ==> #[trigger] own@[j].start < own@[j].end,
            sorted(out@),
            i < map@.len() ==> forall|t: int|
                0 <= t < out@.len() ==> #[trigger] out@[t].end <= map@[i as int].start,
            forall|a: int, k: Kind|
                #![trigger has(out@, a, k)]
                has(out@, a, k) == spec::restricted(map@.subrange(0, i as int), own@, a, k),
        decreases map.len() - i,
    {
        let m = map[i];
        match m.kind {
            Kind::Ram => {
                let mut pieces = split(m, own);
                proof {
                    proofs::lemma_step(map@, own@, i as int, out@, pieces@);
                }
                out.append(&mut pieces);
            },
            _ => {
                proof {
                    let one = Seq::<Region>::empty().push(m);
                    assert forall|a: int, k: Kind|
                        #![trigger has(one, a, k)]
                        has(one, a, k) == m.has(a, k) by {
                        proofs::lemma_push(Seq::empty(), m, a, k);
                    }
                    proofs::lemma_sorted_push(Seq::empty(), m);
                    proofs::lemma_step(map@, own@, i as int, out@, one);
                    assert(out@.push(m) =~= out@ + one);
                }
                out.push(m);
            },
        }
        i += 1;
    }
    proof {
        assert(map@.subrange(0, map@.len() as int) =~= map@);
    }
    out
}

} // verus!
