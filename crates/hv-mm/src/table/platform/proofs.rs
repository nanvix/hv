// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_boot::info::Frames;
use hv_boot::map::Kind;
use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::prelude::*;

use super::spec::{
    address_bits, apart, frame_limit, hv_frames, is_ones, nonempty, ram, range, root_ram, spare,
    table_region, table_regions,
};
use super::*;
use crate::table::build::proofs::{
    lemma_described_dom, lemma_described_rest, lemma_described_root, lemma_described_take,
    lemma_with_ranges, lemma_with_ranges_dom,
};
use crate::table::build::spec::{booted, covered, hv_ranges, initial, with_ranges};
use crate::table::iommu::spec::{reserved, unit_ranges};
use crate::table::spec::with_range;

verus! {

/// The processor's physical addresses reach from 4 GiB to 2^52 bytes.
pub(super) proof fn lemma_frame_limit(address_sizes: u32)
    ensures
        LOW_FRAMES <= frame_limit(address_sizes) <= hv_boot::info::MAX_FRAMES,
{
    let n = (address_bits(address_sizes) - 12) as u64;
    assert(hv_boot::info::MAX_FRAMES == 0x100_0000_0000) by (compute);
    assert(0x10_0000 <= 1u64 << n <= 0x100_0000_0000) by (bit_vector)
        requires
            20 <= n <= 40,
    ;
}

/// Without its regions from `n` on, which are all spare, a sorted memory map describes the same
/// table.
pub(super) proof fn lemma_needed(regions: Seq<hv_boot::regions::Region>, n: int, limit: u64)
    requires
        0 <= n <= regions.len(),
        forall|i: int| n <= i < regions.len() ==> spare(#[trigger] regions[i], limit),
    ensures
        apart(regions) ==> initial(table_regions(regions.take(n)), limit as nat) == initial(
            table_regions(regions),
            limit as nat,
        ),
{
    if apart(regions) {
        let all = table_regions(regions);
        assert(table_regions(regions.take(n)) =~= all.take(n));
        assert forall|i: int, j: int|
            #![trigger all[i], all[j]]
            0 <= i < j < all.len() implies all[i].end() <= all[j].start by {
            assert(all[i] == table_region(regions[i]) && all[j] == table_region(regions[j]));
        }
        assert forall|i: int| n <= i < all.len() implies (#[trigger] all[i]).kind is Reserved by {
            assert(all[i] == table_region(regions[i]) && spare(regions[i], limit));
        }
        lemma_described_take(all, n, n, limit as nat);
        lemma_described_rest(all, n, all.len() as int, limit as nat);
    }
}

/// A frame of one of `frames` lies in one of their nonempty ranges, as the table's.
pub(super) proof fn lemma_nonempty(frames: Seq<Frames>, i: int, f: nat)
    requires
        0 <= i < frames.len(),
        frames[i].contains(f),
    ensures
        covered(nonempty(frames), f),
    decreases frames.len(),
{
    let rest = frames.drop_last();
    let ranges = nonempty(frames);
    if i == frames.len() - 1 {
        let k = nonempty(rest).len() as int;
        assert(ranges == nonempty(rest).push(range(frames[i])));
        assert(ranges[k].start <= f < ranges[k].end());
    } else {
        assert(rest[i] == frames[i]);
        lemma_nonempty(rest, i, f);
        let k = choose|k: int|
            0 <= k < nonempty(rest).len() && nonempty(rest)[k].start <= f < #[trigger] nonempty(
                rest,
            )[k].end();
        assert(ranges[k] == nonempty(rest)[k]);
        assert(ranges[k].start <= f < ranges[k].end());
    }
}

/// The table makes every frame of `frames` hv's if it makes their nonempty ranges hv's.
pub(super) proof fn lemma_hv_frames(m: Map<Frame, FrameState>, frames: Seq<Frames>)
    requires
        hv_ranges(m, nonempty(frames), nonempty(frames).len() as int),
    ensures
        hv_frames(m, frames, None),
{
    let ranges = nonempty(frames);
    assert forall|i: int, f: nat|
        #![trigger frames[i], m[f]]
        0 <= i < frames.len() && frames[i].contains(f) && !is_ones(None, f) implies m.contains_key(
        f,
    ) && m[f] is Hv by {
        lemma_nonempty(frames, i, f);
        let k = choose|k: int|
            0 <= k < ranges.len() && ranges[k].start <= f < #[trigger] ranges[k].end();
        assert(ranges[k].start <= f < ranges[k].end());
    }
}

/// A frame of the table that hv boots with is the root's only if the memory map lists it as RAM:
/// hv's ranges, the firmware's, and the MMIO that hv keeps make none of their frames the root's.
pub(super) proof fn lemma_root_ram(
    m: Map<Frame, FrameState>,
    regions: Seq<hv_boot::regions::Region>,
    limit: nat,
    hv: Seq<Range>,
    firmware: Seq<Range>,
    kept: Seq<Range>,
)
    requires
        m == booted(table_regions(regions), limit, hv, firmware, kept),
    ensures
        root_ram(m, regions),
{
    broadcast use vstd::set_lib::range_set_properties;

    let described = table_regions(regions);
    let initial = initial(described, limit);
    let held = with_ranges(initial, hv, FrameState::Hv);
    let reserved = with_ranges(held, firmware, FrameState::Reserved);
    lemma_described_dom(described, described.len() as int, limit);
    lemma_with_ranges_dom(initial, hv, FrameState::Hv);
    lemma_with_ranges_dom(held, firmware, FrameState::Reserved);
    lemma_with_ranges_dom(reserved, kept, FrameState::Hv);
    assert forall|f: Frame| m.contains_key(f) && (#[trigger] m[f]) is Root implies ram(
        regions,
        f,
    ) by {
        lemma_with_ranges(reserved, kept, FrameState::Hv, f);
        lemma_with_ranges(held, firmware, FrameState::Reserved, f);
        lemma_with_ranges(initial, hv, FrameState::Hv, f);
        lemma_described_root(described, described.len() as int, limit, f);
        let j = choose|j: int|
            0 <= j < described.len() && #[trigger] described[j].contains(f)
                && described[j].kind is Ram;
        assert(described[j] == table_region(regions[j]));
        assert(regions[j].kind == Kind::Ram);
    }
}

/// Lending hv's frame `ones`, which none of the `units` holds, keeps the facts of the table that
/// hv boots with, `m`, but that `ones` is reserved rather than hv's.
pub(super) proof fn lemma_lent(
    m: Map<Frame, FrameState>,
    frames: Seq<Frames>,
    regions: Seq<hv_boot::regions::Region>,
    memory: Seq<Reserved>,
    units: Seq<Unit>,
    ones: u64,
)
    requires
        hv_frames(m, frames, None),
        hv_ranges(m, unit_ranges(units), units.len() as int),
        reserved(m, memory),
        root_ram(m, regions),
        !covered(unit_ranges(units), ones as nat),
    ensures
        ({
            let lent = with_range(m, ones as nat, (ones + 1) as nat, FrameState::Reserved);
            &&& hv_frames(lent, frames, Some(ones))
            &&& hv_ranges(lent, unit_ranges(units), units.len() as int)
            &&& reserved(lent, memory)
            &&& root_ram(lent, regions)
        }),
{
    let lent = with_range(m, ones as nat, (ones + 1) as nat, FrameState::Reserved);
    let ranges = unit_ranges(units);
    assert forall|i: int, f: nat|
        #![trigger frames[i], lent[f]]
        0 <= i < frames.len() && frames[i].contains(f) && !is_ones(
            Some(ones),
            f,
        ) implies lent.contains_key(f) && lent[f] is Hv by {
        assert(m.contains_key(f) && m[f] is Hv);
    }
    assert forall|i: int, f: nat|
        #![trigger ranges[i], lent[f]]
        0 <= i < units.len() && ranges[i].start <= f < ranges[i].end() implies lent.contains_key(f)
        && lent[f] is Hv by {
        assert(m.contains_key(f) && m[f] is Hv);
        if f == ones as nat {
            assert(covered(ranges, ones as nat));
        }
    }
    assert forall|i: int, f: nat|
        #![trigger memory[i], lent[f]]
        0 <= i < memory.len() && memory[i].spec_frames().start <= f
            < memory[i].spec_frames().end() implies lent.contains_key(f) && lent[f] is Reserved by {
        assert(m.contains_key(f) && m[f] is Reserved);
    }
    assert forall|f: Frame| lent.contains_key(f) && (#[trigger] lent[f]) is Root implies ram(
        regions,
        f,
    ) by {
        assert(m[f] is Root);
    }
}

} // verus!
