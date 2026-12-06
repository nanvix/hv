// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::Frame;
use hv_spec::state::FrameState;
use vstd::arithmetic::div_mod::lemma_div_is_ordered;
use vstd::prelude::*;

use super::spec::*;
use super::*;
use crate::table::build::proofs::{lemma_with_ranges, lemma_with_ranges_dom};
use crate::table::build::spec::{booted, covered, initial, with_ranges};

verus! {

/// A unit's registers take from one page to 2^15 pages.
pub(super) proof fn lemma_register_bytes(size: u8)
    ensures
        ((size & 0xf) as u64) < 64,
        0x1000 <= spec::register_bytes(size) <= 0x800_0000,
{
    let n = (size & 0xf) as u64;
    assert(n <= 15) by (bit_vector)
        requires
            n == (size & 0xf) as u64,
    ;
    assert(0x1000 <= 0x1000u64 << n <= 0x800_0000) by (bit_vector)
        requires
            n <= 15,
    ;
}

/// The frames that bytes `base..=last` touch start at `base`'s frame and end after `last`'s,
/// below the frame of the address space's end.
pub(super) proof fn lemma_touched(base: nat, last: nat)
    requires
        base <= last <= u64::MAX,
    ensures
        touched(base, last).start == base / 0x1000,
        touched(base, last).end() == last / 0x1000 + 1,
        touched(base, last).end() <= 0x10_0000_0000_0000,
{
    lemma_div_is_ordered(base as int, last as int, 0x1000);
    lemma_div_is_ordered(last as int, u64::MAX as int, 0x1000);
    assert(u64::MAX as int / 0x1000 == 0xf_ffff_ffff_ffff);
}

/// There are as many units' frames as units.
pub(super) proof fn lemma_unit_ranges_len(units: Seq<Unit>)
    ensures
        unit_ranges(units).len() == units.len(),
{
}

/// The frames of valid unit `k` in `units` are its registers', and end below the frame of the
/// address space's end.
pub(super) proof fn lemma_unit_range(units: Seq<Unit>, k: int)
    requires
        0 <= k < units.len(),
        forall|j: int| 0 <= j < units.len() ==> (#[trigger] units[j]).valid(),
    ensures
        unit_ranges(units).len() == units.len(),
        unit_ranges(units)[k] == units[k].spec_frames(),
        units[k].spec_frames().end() <= 0x10_0000_0000_0000,
{
    assert(units[k].valid());
    lemma_register_bytes(units[k].size);
    lemma_touched(units[k].base as nat, units[k].last());
}

/// The table that hv boots with from the IOMMU's records reserves every frame that reserved memory
/// touches, when that memory lies below the limit and shares no frame with a unit's: hv makes the
/// units' frames its own after it reserves the reserved memory's frames.
pub(super) proof fn lemma_reserved(
    m: Map<Frame, FrameState>,
    regions: Seq<Region>,
    limit: nat,
    hv: Seq<Range>,
    memory: Seq<Reserved>,
    units: Seq<Unit>,
)
    requires
        m == booted(regions, limit, hv, reserved_ranges(memory), unit_ranges(units)),
        m.dom() == Set::<Frame>::range(0, limit),
        forall|j: int| 0 <= j < memory.len() ==> (#[trigger] memory[j]).valid(),
        forall|j: int|
            0 <= j < memory.len() ==> #[trigger] reserved_ranges(memory)[j].end() <= limit,
        forall|j: int, k: int|
            #![trigger memory[j], units[k]]
            0 <= j < memory.len() && 0 <= k < units.len() ==> !share(memory[j], units[k]),
    ensures
        reserved(m, memory),
{
    broadcast use vstd::set_lib::range_set_properties;

    let firmware = reserved_ranges(memory);
    let kept = unit_ranges(units);
    let held = with_ranges(initial(regions, limit), hv, FrameState::Hv);
    let marked = with_ranges(held, firmware, FrameState::Reserved);
    lemma_with_ranges_dom(initial(regions, limit), hv, FrameState::Hv);
    lemma_with_ranges_dom(held, firmware, FrameState::Reserved);
    lemma_with_ranges_dom(marked, kept, FrameState::Hv);
    assert forall|i: int, f: nat|
        #![trigger memory[i], m[f]]
        0 <= i < memory.len() && memory[i].spec_frames().start <= f
            < memory[i].spec_frames().end() implies m.contains_key(f) && m[f] is Reserved by {
        assert(firmware[i] == memory[i].spec_frames());
        assert(firmware[i].end() <= limit);
        assert(m.contains_key(f));
        lemma_with_ranges(held, firmware, FrameState::Reserved, f);
        assert(covered(firmware, f));
        lemma_with_ranges(marked, kept, FrameState::Hv, f);
        if covered(kept, f) {
            let k = choose|k: int|
                0 <= k < kept.len() && kept[k].start <= f < #[trigger] kept[k].end();
            assert(kept[k] == units[k].spec_frames());
            assert(!share(memory[i], units[k]));
        }
    }
}

} // verus!
