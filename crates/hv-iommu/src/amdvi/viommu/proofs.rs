// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: the decoded bases are aligned to their regions' sizes, `find` keeps the walk's offsets
//! as it pushes each block, and the units that hv keeps hold exactly the frames of the regions that
//! firmware enabled.

use hv_mm::table::build::spec::covered;
use hv_mm::table::iommu::spec::{register_bytes, unit_ranges};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};
use vstd::prelude::*;

use super::spec::{block_units, decoded, in_region, kept, units};
use super::*;

verus! {

/// Prepending no offsets keeps `rest`.
pub proof fn lemma_prepend_empty(rest: Option<Seq<u16>>)
    ensures
        spec::prepend(Seq::empty(), rest) == rest,
{
    match rest {
        Some(r) => assert(Seq::<u16>::empty() + r =~= r),
        None => {},
    }
}

/// The end of the list adds no offsets.
pub proof fn lemma_prepend_end(head: Seq<u16>)
    ensures
        spec::prepend(head, Some(Seq::empty())) == Some(head),
{
    assert(head + Seq::<u16>::empty() =~= head);
}

/// Prepending `head`, then `at`, is prepending `head` with `at` after it.
pub proof fn lemma_prepend_push(head: Seq<u16>, at: u16, rest: Option<Seq<u16>>)
    ensures
        spec::prepend(head, spec::prepend(seq![at], rest)) == spec::prepend(head + seq![at], rest),
{
    match rest {
        Some(r) => assert(head + (seq![at] + r) =~= (head + seq![at]) + r),
        None => {},
    }
}

/// Each region's decoded base is aligned to the region's size: its base field's low bit is the
/// region's size's.
pub proof fn lemma_decode(vf_low: u32, vf_high: u32, cntl_low: u32, cntl_high: u32)
    ensures
        (((vf_high as u64) << 32u64) | ((vf_low & VF_BASE) as u64)) % 0x1000_0000 == 0,
        (((cntl_high as u64) << 32u64) | ((cntl_low & CNTL_BASE) as u64)) % 0x40_0000 == 0,
{
    assert((((vf_high as u64) << 32u64) | ((vf_low & 0xf000_0000u32) as u64)) % 0x1000_0000 == 0)
        by (bit_vector);
    assert((((cntl_high as u64) << 32u64) | ((cntl_low & 0xffc0_0000u32) as u64)) % 0x40_0000 == 0)
        by (bit_vector);
}

/// A decoded block's regions end at or below the end of the address space.
pub proof fn lemma_fits(b: Block)
    requires
        decoded(b),
    ensures
        b.vf <= 0xffff_ffff_f000_0000,
        b.cntl <= 0xffff_ffff_ffc0_0000,
{
    let (vf, cntl) = (b.vf, b.cntl);
    assert(vf % 0x1000_0000 == 0 ==> vf <= 0xffff_ffff_f000_0000) by (bit_vector);
    assert(cntl % 0x40_0000 == 0 ==> cntl <= 0xffff_ffff_ffc0_0000) by (bit_vector);
}

/// A unit at a page-aligned base, whose registers take `pages` pages below the end of the address
/// space, holds the frames from its base's to `pages` past it.
proof fn lemma_unit(u: Unit, pages: nat)
    requires
        u.base % 0x1000 == 0,
        1 <= pages,
        register_bytes(u.size) == pages * 0x1000,
        u.base + pages * 0x1000 <= 0x1_0000_0000_0000_0000,
    ensures
        u.valid(),
        u.spec_frames().start == u.base / 0x1000,
        u.spec_frames().end() == u.base / 0x1000 + pages,
{
    let q = u.base as int / 0x1000;
    lemma_fundamental_div_mod(u.base as int, 0x1000);
    assert(u.last() == 0x1000 * (q + pages - 1) + 0xfff);
    lemma_fundamental_div_mod_converse(u.last() as int, 0x1000, q + pages - 1, 0xfff);
}

/// The frames of the ranges of `a + c` are those of `a`'s and of `c`'s.
proof fn lemma_covered_concat(a: Seq<Unit>, c: Seq<Unit>)
    ensures
        forall|f: nat| #[trigger]
            covered(unit_ranges(a + c), f) <==> covered(unit_ranges(a), f) || covered(
                unit_ranges(c),
                f,
            ),
{
    let (ra, rc, r) = (unit_ranges(a), unit_ranges(c), unit_ranges(a + c));
    assert(r =~= ra + rc);
    assert forall|f: nat| #[trigger] covered(r, f) <==> covered(ra, f) || covered(rc, f) by {
        if covered(r, f) {
            let k = choose|k: int| 0 <= k < r.len() && r[k].start <= f < #[trigger] r[k].end();
            if k < ra.len() {
                assert(ra[k] == r[k]);
            } else {
                assert(rc[k - ra.len()] == r[k]);
            }
        }
        if covered(ra, f) {
            let k = choose|k: int| 0 <= k < ra.len() && ra[k].start <= f < #[trigger] ra[k].end();
            assert(r[k] == ra[k]);
        }
        if covered(rc, f) {
            let k = choose|k: int| 0 <= k < rc.len() && rc[k].start <= f < #[trigger] rc[k].end();
            assert(r[k + ra.len()] == rc[k]);
        }
    }
}

/// A single unit's ranges cover exactly its own frames.
proof fn lemma_covered_one(u: Unit)
    ensures
        forall|f: nat| #[trigger]
            covered(unit_ranges(seq![u]), f) <==> u.spec_frames().start <= f
                < u.spec_frames().end(),
{
    let r = unit_ranges(seq![u]);
    assert(r.len() == 1 && r[0] == u.spec_frames());
    assert forall|f: nat| #[trigger]
        covered(r, f) <==> u.spec_frames().start <= f < u.spec_frames().end() by {
        if u.spec_frames().start <= f < u.spec_frames().end() {
            assert(r[0].start <= f < r[0].end());
        }
    }
}

/// The units of a decoded block are valid, and hold exactly the frames of its enabled regions.
proof fn lemma_block(b: Block)
    requires
        decoded(b),
    ensures
        forall|k: int| 0 <= k < block_units(b).len() ==> (#[trigger] block_units(b)[k]).valid(),
        forall|f: nat| #[trigger] covered(unit_ranges(block_units(b)), f) <==> in_region(b, f),
{
    lemma_fits(b);
    let (vf, cntl) = (b.vf, b.cntl);
    assert(vf % 0x1000 == 0 && (vf + 0x800_0000) % 0x1000 == 0) by (bit_vector)
        requires
            vf % 0x1000_0000 == 0,
            vf <= 0xffff_ffff_f000_0000,
    ;
    assert(cntl % 0x1000 == 0) by (bit_vector)
        requires
            cntl % 0x40_0000 == 0,
    ;
    assert(0x1000u64 << ((15u8 & 0xfu8) as u64) == 0x800_0000u64) by (bit_vector);
    assert(0x1000u64 << ((10u8 & 0xfu8) as u64) == 0x40_0000u64) by (bit_vector);
    let low = Unit { base: vf, size: VF_UNIT };
    let high = Unit { base: (vf + VF_UNIT_BYTES) as u64, size: VF_UNIT };
    let control = Unit { base: cntl, size: CNTL_UNIT };
    lemma_unit(low, 0x8000);
    lemma_unit(high, 0x8000);
    lemma_unit(control, 0x400);
    lemma_fundamental_div_mod(vf as int, 0x1000);
    lemma_fundamental_div_mod_converse(
        (vf + VF_UNIT_BYTES) as int,
        0x1000,
        vf as int / 0x1000 + 0x8000,
        0,
    );
    lemma_covered_one(low);
    lemma_covered_one(high);
    lemma_covered_one(control);
    let halves = if b.vf_enabled {
        seq![low, high]
    } else {
        Seq::empty()
    };
    let rest = if b.cntl_enabled {
        seq![control]
    } else {
        Seq::empty()
    };
    assert(block_units(b) == halves + rest);
    assert(seq![low, high] =~= seq![low] + seq![high]);
    lemma_covered_concat(seq![low], seq![high]);
    lemma_covered_concat(halves, rest);
    assert forall|f: nat| #[trigger]
        covered(unit_ranges(block_units(b)), f) <==> in_region(b, f) by {
        if !b.vf_enabled {
            assert(unit_ranges(halves).len() == 0);
        }
        if !b.cntl_enabled {
            assert(unit_ranges(rest).len() == 0);
        }
    }
    assert forall|k: int| 0 <= k < block_units(b).len() implies (#[trigger] block_units(
        b,
    )[k]).valid() by {
        let u = block_units(b)[k];
        assert(u == low || u == high || u == control);
    }
}

/// The units of decoded blocks are valid, and hold exactly the frames of the regions that the
/// blocks enabled.
pub proof fn lemma_units(blocks: Seq<Block>)
    requires
        forall|i: int| 0 <= i < blocks.len() ==> #[trigger] decoded(blocks[i]),
    ensures
        forall|k: int| 0 <= k < units(blocks).len() ==> (#[trigger] units(blocks)[k]).valid(),
        forall|f: nat| #[trigger] covered(unit_ranges(units(blocks)), f) <==> kept(blocks, f),
    decreases blocks.len(),
{
    if blocks.len() == 0 {
        assert forall|f: nat| #[trigger]
            covered(unit_ranges(units(blocks)), f) <==> kept(blocks, f) by {
            assert(unit_ranges(units(blocks)).len() == 0);
        }
    } else {
        let rest = blocks.drop_last();
        let last = blocks.last();
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] decoded(rest[i]) by {
            assert(rest[i] == blocks[i]);
        }
        assert(decoded(blocks[blocks.len() - 1]));
        lemma_units(rest);
        lemma_block(last);
        lemma_covered_concat(units(rest), block_units(last));
        assert forall|f: nat| #[trigger]
            kept(blocks, f) <==> kept(rest, f) || in_region(last, f) by {
            if kept(blocks, f) {
                let i = choose|i: int| 0 <= i < blocks.len() && #[trigger] in_region(blocks[i], f);
                if i < rest.len() {
                    assert(rest[i] == blocks[i]);
                }
            }
            if kept(rest, f) {
                let i = choose|i: int| 0 <= i < rest.len() && #[trigger] in_region(rest[i], f);
                assert(blocks[i] == rest[i]);
            }
            if in_region(last, f) {
                assert(blocks[blocks.len() - 1] == last);
            }
        }
        let (front, back) = (units(rest), block_units(last));
        assert forall|k: int| 0 <= k < units(blocks).len() implies (#[trigger] units(
            blocks,
        )[k]).valid() by {
            if k < front.len() {
                assert(units(blocks)[k] == front[k]);
            } else {
                assert(units(blocks)[k] == back[k - front.len()]);
            }
        }
    }
}

} // verus!
