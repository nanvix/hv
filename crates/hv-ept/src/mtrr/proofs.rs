// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the memory types that the MTRRs give. hv-hwspec's `mtrr_memory_type` asks
//! whether one type is the only one that the variable ranges give; assuming that no type is
//! starts a matching loop, so each lemma proves one case of it on its own.

use vstd::prelude::*;

use super::spec::*;
use super::{FIXED_END, FOUR_GIB, PHYS_END, TOM2_ADDR, TOM2_EN, TOM2_FORCE_WB};
use hv_hwspec::bits::{bit, bits, mask};
use hv_hwspec::memtype::{
    MemType, Mtrrs, mtrr_memory_type, mtrr_type, variable_range_maps, variable_type,
};
use hv_hwspec::svm::mtrr::amd_mtrr_memory_type;

verus! {

/// A type field, of a variable range or of the default type, is bits 7:0.
pub proof fn lemma_type_field(v: u64)
    ensures
        bits(v, 7, 0) == v & 0xff,
{
    assert(mask(7, 0) == 0xff) by {
        assert((u64::MAX >> 56u64) & (u64::MAX << 0u64) == 0xffu64) by (bit_vector);
    }
    assert((v & 0xffu64) >> 0u64 == v & 0xffu64) by (bit_vector);
}

/// A variable range of type `t` maps `pa` exactly when `variable_type` says so.
proof fn lemma_type_range(m: Mtrrs, pa: u64, t: u64)
    ensures
        variable_type(m, pa, t) == exists|j: int|
            0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) && type_at(m, j) == t,
{
    if variable_type(m, pa, t) {
        let k = choose|k: int|
            0 <= k < m.variable.len() && #[trigger] variable_range_maps(m, m.variable[k], pa)
                && bits(m.variable[k].0, 7, 0) == t;
        assert(maps_at(m, k, pa));
    }
}

/// Where the MTRRs apply and no variable range maps `pa`, it gets the default type.
proof fn lemma_no_range(m: Mtrrs, pa: u64)
    requires
        bit(m.def_type, 11),
        !(pa < 0x10_0000 && bit(m.def_type, 10)),
        forall|j: int| 0 <= j < m.variable.len() ==> !#[trigger] maps_at(m, j, pa),
    ensures
        mtrr_memory_type(m, pa) == mtrr_type(bits(m.def_type, 7, 0)),
{
    assert forall|t: u64| !#[trigger] variable_type(m, pa, t) by {
        lemma_type_range(m, pa, t);
    }
}

/// Where a variable range of type UC maps `pa`, it's UC.
proof fn lemma_uc_range(m: Mtrrs, pa: u64, j: int)
    requires
        bit(m.def_type, 11),
        !(pa < 0x10_0000 && bit(m.def_type, 10)),
        0 <= j < m.variable.len(),
        maps_at(m, j, pa),
        type_at(m, j) == 0,
    ensures
        mtrr_memory_type(m, pa) == Some(MemType::Uc),
{
    lemma_type_range(m, pa, 0);
}

/// Where the variable ranges that map `pa` all have the type of range `j`, which does, it gets
/// that type.
proof fn lemma_one_type(m: Mtrrs, pa: u64, j: int)
    requires
        bit(m.def_type, 11),
        !(pa < 0x10_0000 && bit(m.def_type, 10)),
        0 <= j < m.variable.len(),
        maps_at(m, j, pa),
        forall|k: int|
            0 <= k < m.variable.len() && #[trigger] maps_at(m, k, pa) ==> type_at(m, k) == type_at(
                m,
                j,
            ),
    ensures
        mtrr_memory_type(m, pa) == mtrr_type(type_at(m, j)),
{
    let t = type_at(m, j);
    lemma_type_range(m, pa, t);
    assert forall|u: u64| variable_type(m, pa, u) implies u == t by {
        lemma_type_range(m, pa, u);
    }
    let c = choose|u: u64| #[trigger] variable_type(m, pa, u);
    assert(variable_type(m, pa, c));
    lemma_type_range(m, pa, 0);
}

/// Where variable ranges of two types map `pa`, none of type UC, it's WT if they're all WT or
/// WB, and undefined otherwise.
proof fn lemma_mixed(m: Mtrrs, pa: u64, j: int, k: int)
    requires
        bit(m.def_type, 11),
        !(pa < 0x10_0000 && bit(m.def_type, 10)),
        0 <= j < m.variable.len(),
        0 <= k < m.variable.len(),
        maps_at(m, j, pa),
        maps_at(m, k, pa),
        type_at(m, j) != type_at(m, k),
        forall|n: int|
            0 <= n < m.variable.len() && #[trigger] maps_at(m, n, pa) ==> type_at(m, n) != 0,
    ensures
        mtrr_memory_type(m, pa) == if forall|u: u64| #[trigger]
            variable_type(m, pa, u) ==> u == 4 || u == 6 {
            Some(MemType::Wt)
        } else {
            None
        },
{
    lemma_type_range(m, pa, type_at(m, j));
    lemma_type_range(m, pa, type_at(m, k));
    lemma_type_range(m, pa, 0);
}

/// The variable types of `pa` are all WT or WB exactly when the types of the ranges that map it
/// are.
proof fn lemma_wt_wb(m: Mtrrs, pa: u64)
    ensures
        (forall|u: u64| #[trigger] variable_type(m, pa, u) ==> u == 4 || u == 6) == (forall|j: int|
            0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) ==> type_at(m, j) == 4
                || type_at(m, j) == 6),
{
    assert forall|j: int|
        0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) && (forall|u: u64| #[trigger]
            variable_type(m, pa, u) ==> u == 4 || u == 6) implies type_at(m, j) == 4 || type_at(
        m,
        j,
    ) == 6 by {
        lemma_type_range(m, pa, type_at(m, j));
    }
    assert forall|u: u64| #[trigger]
        variable_type(m, pa, u) && (forall|j: int|
            0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) ==> type_at(m, j) == 4
                || type_at(m, j) == 6) implies u == 4 || u == 6 by {
        lemma_type_range(m, pa, u);
    }
}

/// The memory type that the MTRRs give `pa` is what a pass over the variable ranges shows.
pub proof fn lemma_mtrr_type(
    m: Mtrrs,
    pa: u64,
    any: bool,
    uc: bool,
    first: u64,
    same: bool,
    wt_wb: bool,
)
    requires
        scanned(m, pa, any, uc, first, same, wt_wb),
    ensures
        mtrr_memory_type(m, pa) == from_scan(m, pa, any, uc, first, same, wt_wb),
{
    if bit(m.def_type, 11) && !(pa < 0x10_0000 && bit(m.def_type, 10)) {
        if !any {
            lemma_no_range(m, pa);
        } else if uc {
            let j = choose|j: int|
                0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) && type_at(m, j) == 0;
            lemma_uc_range(m, pa, j);
        } else {
            let j = choose|j: int|
                0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) && type_at(m, j) == first;
            if same {
                lemma_one_type(m, pa, j);
            } else {
                let k = choose|k: int|
                    !(0 <= k < m.variable.len() && #[trigger] maps_at(m, k, pa) ==> type_at(m, k)
                        == first);
                lemma_mixed(m, pa, j, k);
                lemma_wt_wb(m, pa);
            }
        }
    }
}

/// The end of the fixed range that holds `pa` lies after it, by 1 MiB, on a frame boundary, and
/// every address up to it lies in that fixed range.
pub proof fn lemma_fixed_end(pa: u64)
    requires
        pa < 0x10_0000,
    ensures
        pa < fixed_end(pa) <= 0x10_0000,
        fixed_end(pa) % 0x1000 == 0,
        forall|x: u64| pa <= x < fixed_end(pa) ==> #[trigger] same_fixed(x, pa),
{
    assert forall|x: u64| pa <= x < fixed_end(pa) implies #[trigger] same_fixed(x, pa) by {
        if pa < 0x8_0000 {
            assert(x / 0x1_0000 == pa / 0x1_0000);
        } else if pa < 0xc_0000 {
            assert(x / 0x4000 == pa / 0x4000);
        } else {
            assert(x / 0x1000 == pa / 0x1000);
        }
    }
}

/// With the fixed ranges on, the addresses in the fixed range of `pa` get its memory type.
pub proof fn lemma_same_fixed(m: Mtrrs, x: u64, pa: u64)
    requires
        bit(m.def_type, 10),
        pa < 0x10_0000,
        same_fixed(x, pa),
    ensures
        mtrr_memory_type(m, x) == mtrr_memory_type(m, pa),
{
}

/// Where `mask & field`, the bits of a mask that `field` selects, isn't empty, it ends the block
/// of `pa`: the bits below its lowest bit are bits 11:0 and more, so the block's last address,
/// `pa` with them set, lies below 2^52 and just before a frame boundary.
pub proof fn lemma_block_end(pa: u64, mask: u64, field: u64, maxphyaddr: u64)
    requires
        13 <= maxphyaddr <= 52,
        field == hv_hwspec::bits::mask((maxphyaddr - 1) as u64, 12),
        mask & field != 0,
        pa < 0x10_0000_0000_0000,
    ensures
        pa <= pa | ((((mask & field) - 1) as u64) & !(mask & field)) < 0x10_0000_0000_0000,
        (pa | ((((mask & field) - 1) as u64) & !(mask & field))) % 0x1000 == 0xfff,
{
    let hi = (maxphyaddr - 1) as u64;
    let mm = mask & field;
    let last = pa | (((mm - 1) as u64) & !mm);
    assert(field == (u64::MAX >> ((63 - hi) as u64)) & (u64::MAX << 12u64));
    assert(pa <= last && last < 0x10_0000_0000_0000u64 && last % 0x1000 == 0xfff) by (bit_vector)
        requires
            field == (u64::MAX >> ((63 - hi) as u64)) & (u64::MAX << 12u64),
            12 <= hi <= 51,
            mm == mask & field,
            mm != 0,
            pa < 0x10_0000_0000_0000u64,
            last == pa | (((mm - 1) as u64) & !mm),
    ;
}

/// The addresses in the block of `pa` that the lowest bit of `mask & field` selects agree with
/// `pa` in every bit of `mask & field`.
pub proof fn lemma_block(x: u64, pa: u64, mask: u64, field: u64)
    requires
        mask & field != 0,
        pa <= x <= pa | ((((mask & field) - 1) as u64) & !(mask & field)),
    ensures
        x & mask & field == pa & mask & field,
{
    let mm = mask & field;
    let last = pa | (((mm - 1) as u64) & !mm);
    assert(x & mask & field == pa & mask & field) by (bit_vector)
        requires
            mm == mask & field,
            mm != 0,
            pa <= x <= last,
            last == pa | (((mm - 1) as u64) & !mm),
    ;
}

/// The bits of `mm` with every bit under the lowest of them. Where the bits of `mm` are contiguous,
/// that's a power of two less one: every bit up to the highest.
pub open spec fn top(mm: u64) -> u64 {
    mm | (((mm - 1) as u64) & !mm)
}

/// `top` of the bits of a mask that `field` selects lies within MAXPHYADDR, and holds bits 11:0.
pub proof fn lemma_top(mask: u64, field: u64, maxphyaddr: u64)
    requires
        13 <= maxphyaddr <= 52,
        field == hv_hwspec::bits::mask((maxphyaddr - 1) as u64, 12),
        mask & field != 0,
    ensures
        top(mask & field) < 0x10_0000_0000_0000,
        top(mask & field) & 0xfff == 0xfff,
        mask & field & 0xfff == 0,
{
    let hi = (maxphyaddr - 1) as u64;
    assert(field == (u64::MAX >> ((63 - hi) as u64)) & (u64::MAX << 12u64));
    assert(field & 0xfff == 0 && field < 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            field == (u64::MAX >> ((63 - hi) as u64)) & (u64::MAX << 12u64),
            12 <= hi <= 51,
    ;
    let mm = mask & field;
    let t = top(mm);
    assert(t < 0x10_0000_0000_0000u64 && t & 0xfff == 0xfff && mm & 0xfff == 0) by (bit_vector)
        requires
            field & 0xfff == 0,
            field < 0x10_0000_0000_0000u64,
            mm == mask & field,
            mm != 0,
            t == mm | (((mm - 1) as u64) & !mm),
    ;
}

/// What `range_end` needs of a contiguous mask: `t`, the `top` of `mm`, the bits of `mask` that
/// `field` selects, is a power of two less one, and `below` is its bits under those of `mm`. So the
/// range's block, from `start` for `below + 1` bytes, ends within `t`, and the period of `pa`, its
/// bits above `t`, ends at 2^52 at the latest; every edge is a frame boundary.
pub proof fn lemma_contiguous(pa: u64, base: u64, mask: u64, field: u64, maxphyaddr: u64)
    requires
        13 <= maxphyaddr <= 52,
        field == hv_hwspec::bits::mask((maxphyaddr - 1) as u64, 12),
        mask & field != 0,
        top(mask & field) & ((top(mask & field) + 1) as u64) == 0,
        pa < 0x10_0000_0000_0000,
    ensures
        ({
            let (mm, t) = (mask & field, top(mask & field));
            let below = ((mm - 1) as u64) & !mm;
            let (start, off) = (base & mm, pa & t);
            let period = pa - off;
            &&& off <= pa
            &&& off <= t
            &&& start & mm == start
            &&& start + below <= t
            &&& period + t + 1 <= 0x10_0000_0000_0000
            &&& (period + start) % 0x1000 == 0
            &&& (period + start + below + 1) % 0x1000 == 0
            &&& (period + t + 1) % 0x1000 == 0
        }),
{
    lemma_top(mask, field, maxphyaddr);
    let mm = mask & field;
    let t = top(mm);
    let below = ((mm - 1) as u64) & !mm;
    let start = base & mm;
    let off = pa & t;
    assert(off <= pa && off <= t && start & mm == start && start + below <= t) by (bit_vector)
        requires
            mm != 0,
            below == ((mm - 1) as u64) & !mm,
            t == mm | below,
            start == base & mm,
            off == pa & t,
    ;
    let period = (pa - off) as u64;
    assert({
        &&& period + t + 1 <= 0x10_0000_0000_0000u64
        &&& (period + start) % 0x1000 == 0
        &&& (period + start + below + 1) % 0x1000 == 0
        &&& (period + t + 1) % 0x1000 == 0
    }) by (bit_vector)
        requires
            mm != 0,
            mm & 0xfff == 0,
            below == ((mm - 1) as u64) & !mm,
            t == mm | below,
            t & ((t + 1) as u64) == 0,
            t & 0xfff == 0xfff,
            t < 0x10_0000_0000_0000u64,
            start == base & mm,
            off == pa & t,
            off <= pa,
            period == pa - off,
            pa < 0x10_0000_0000_0000u64,
    ;
}

/// An address `x` of the period of `pa`, from `pa`'s address with its bits in `t`, the `top` of the
/// mask's bits in `field`, cleared for `t + 1` bytes, holds its offset in the period in those bits,
/// so a variable range with a contiguous mask compares that offset.
pub proof fn lemma_fold(x: u64, pa: u64, base: u64, mask: u64, field: u64)
    requires
        mask & field != 0,
        top(mask & field) & ((top(mask & field) + 1) as u64) == 0,
        top(mask & field) < 0x10_0000_0000_0000,
        pa < 0x10_0000_0000_0000,
        pa - (pa & top(mask & field)) <= x <= pa - (pa & top(mask & field)) + top(mask & field),
    ensures
        x & mask & field == ((x - (pa - (pa & top(mask & field)))) as u64) & (mask & field),
        base & mask & field == base & (mask & field),
{
    let mm = mask & field;
    let t = top(mm);
    let off = pa & t;
    assert(off <= pa) by (bit_vector)
        requires
            off == pa & t,
    ;
    let period = (pa - off) as u64;
    assert(x & mask & field == ((x - period) as u64) & mm) by (bit_vector)
        requires
            mm == mask & field,
            t == mm | (((mm - 1) as u64) & !mm),
            t & ((t + 1) as u64) == 0,
            t < 0x10_0000_0000_0000u64,
            pa < 0x10_0000_0000_0000u64,
            off == pa & t,
            off <= pa,
            period == pa - off,
            period <= x,
            x <= period + t,
    ;
    assert(base & mask & field == base & (mask & field)) by (bit_vector);
}

/// With a contiguous `mm`, which is `top`, a power of two less one, without the bits under its
/// lowest bit, an offset `y` within `top` has its bits in `mm` equal to `start`, which has no bit
/// outside `mm`, exactly when it lies in the block from `start` that those bits span.
pub proof fn lemma_in_block(y: u64, start: u64, mm: u64, top: u64)
    requires
        top & ((top + 1) as u64) == 0,
        mm != 0,
        mm | (((mm - 1) as u64) & !mm) == top,
        start & mm == start,
        y <= top,
    ensures
        (y & mm == start) == (start <= y && y <= start + (((mm - 1) as u64) & !mm)),
{
    let below = ((mm - 1) as u64) & !mm;
    assert((y & mm == start) == (start <= y && y <= start + below)) by (bit_vector)
        requires
            top & ((top + 1) as u64) == 0,
            mm != 0,
            below == ((mm - 1) as u64) & !mm,
            mm | below == top,
            start & mm == start,
            y <= top,
    ;
}

/// A variable range that isn't valid, or whose mask selects no bit, maps every address or none.
pub proof fn lemma_no_block(m: Mtrrs, n: int, pa: u64, field: u64)
    requires
        0 <= n < m.variable.len(),
        field == mask((m.maxphyaddr - 1) as u64, 12),
        !(m.variable[n].1 & (1u64 << 11) != 0 && m.variable[n].1 & field != 0),
    ensures
        forall|x: u64| #[trigger] maps_at(m, n, x) == maps_at(m, n, pa),
{
    let (base, mask_n) = m.variable[n];
    assert forall|x: u64| #[trigger] maps_at(m, n, x) == maps_at(m, n, pa) by {
        assert(mask_n & field == 0 ==> x & mask_n & field == 0 && pa & mask_n & field == 0 && base
            & mask_n & field == 0) by (bit_vector);
    }
}

/// What a pass over the variable ranges finds for `pa`.
proof fn lemma_flags(m: Mtrrs, pa: u64) -> (r: (bool, bool, u64, bool, bool))
    ensures
        scanned(m, pa, r.0, r.1, r.2, r.3, r.4),
{
    let any = exists|j: int| 0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa);
    let uc = exists|j: int|
        0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) && type_at(m, j) == 0;
    let first = if any {
        type_at(m, choose|j: int| 0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa))
    } else {
        0
    };
    let same = forall|j: int|
        0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) ==> type_at(m, j) == first;
    let wt_wb = forall|j: int|
        0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa) ==> type_at(m, j) == 4 || type_at(
            m,
            j,
        ) == 6;
    (any, uc, first, same, wt_wb)
}

/// Addresses that the same variable ranges map, outside the fixed ranges, get the same memory
/// type.
pub proof fn lemma_same_type(m: Mtrrs, pa: u64, x: u64)
    requires
        !(pa < 0x10_0000 && bit(m.def_type, 10)),
        !(x < 0x10_0000 && bit(m.def_type, 10)),
        forall|j: int|
            #![trigger maps_at(m, j, x)]
            #![trigger maps_at(m, j, pa)]
            0 <= j < m.variable.len() ==> maps_at(m, j, x) == maps_at(m, j, pa),
    ensures
        mtrr_memory_type(m, x) == mtrr_memory_type(m, pa),
{
    let (any, uc, first, same, wt_wb) = lemma_flags(m, pa);
    assert(scanned(m, x, any, uc, first, same, wt_wb));
    lemma_mtrr_type(m, pa, any, uc, first, same, wt_wb);
    lemma_mtrr_type(m, x, any, uc, first, same, wt_wb);
}

/// With SYSCFG 0, as hv passes on Intel's processors, the MTRRs' types are hv-hwspec's
/// `mtrr_memory_type`.
pub proof fn lemma_intel(m: Mtrrs, top_mem2: u64, pa: u64)
    ensures
        amd_mtrr_memory_type(m, 0, top_mem2, pa) == mtrr_memory_type(m, pa),
{
    assert(0u64 & (1u64 << 22u64) == 0) by (bit_vector);
}

/// TOP_MEM2's address bits are hv-hwspec's bits 51:23, so its end is 4 KiB aligned and below
/// the end of the addresses.
pub proof fn lemma_tom2_addr(top_mem2: u64)
    ensures
        TOM2_ADDR == mask(51, 23),
        (top_mem2 & TOM2_ADDR) % 0x1000 == 0,
        top_mem2 & TOM2_ADDR < PHYS_END,
{
    assert(mask(51, 23) == 0x000f_ffff_ff80_0000u64) by {
        assert((u64::MAX >> 12u64) & (u64::MAX << 23u64) == 0x000f_ffff_ff80_0000u64)
            by (bit_vector);
    }
    assert((top_mem2 & 0x000f_ffff_ff80_0000u64) % 0x1000 == 0) by (bit_vector);
    assert(top_mem2 & 0x000f_ffff_ff80_0000u64 < 0x10_0000_0000_0000u64) by (bit_vector);
}

/// A scan finds a variable range that maps `pa` exactly when some type is a variable range's for
/// it.
proof fn lemma_no_type(m: Mtrrs, pa: u64, any: bool)
    requires
        any == exists|j: int| 0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa),
    ensures
        any == exists|t: u64| #[trigger] variable_type(m, pa, t),
{
    if any {
        let j = choose|j: int| 0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa);
        lemma_type_range(m, pa, type_at(m, j));
        assert(variable_type(m, pa, type_at(m, j)));
    } else {
        assert forall|t: u64| !#[trigger] variable_type(m, pa, t) by {
            lemma_type_range(m, pa, t);
        }
    }
}

/// AMD's write-back default below TOP_MEM2, as `mtrr_type_at` applies it: with the MTRRs
/// enabled, where no variable range maps `pa` (`any`) above 4 GiB and SYSCFG asks for it, the
/// type is WB below TOP_MEM2 and the default one above, or undefined without MtrrTom2En; the
/// MTRRs' type everywhere else.
pub proof fn lemma_tom2(m: Mtrrs, syscfg: u64, top_mem2: u64, pa: u64, any: bool)
    requires
        any == exists|j: int| 0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa),
    ensures
        amd_mtrr_memory_type(m, syscfg, top_mem2, pa) == if m.def_type & (1u64 << 11) != 0 && !any
            && pa >= FOUR_GIB && syscfg & TOM2_FORCE_WB != 0 {
            if syscfg & TOM2_EN == 0 {
                None
            } else if pa < top_mem2 & TOM2_ADDR {
                Some(MemType::Wb)
            } else {
                mtrr_memory_type(m, pa)
            }
        } else {
            mtrr_memory_type(m, pa)
        },
{
    lemma_no_type(m, pa, any);
    lemma_tom2_addr(top_mem2);
    assert((syscfg & (1u64 << 22u64) != 0) == (syscfg & 0x40_0000u64 != 0)) by (bit_vector);
    assert((syscfg & (1u64 << 21u64) != 0) == (syscfg & 0x20_0000u64 != 0)) by (bit_vector);
}

/// Two addresses get the same memory type, AMD's write-back default below TOP_MEM2 included,
/// where the MTRRs give them the same type, where they lie on the same sides of 4 GiB and of
/// TOP_MEM2 if SYSCFG asks for the default, and where, above the fixed ranges, the same variable
/// ranges map the block from `pa` to `b` that holds them.
pub proof fn lemma_same_amd(m: Mtrrs, syscfg: u64, top_mem2: u64, pa: u64, x: u64, b: u64)
    requires
        pa <= x < b,
        mtrr_memory_type(m, x) == mtrr_memory_type(m, pa),
        m.def_type & (1u64 << 11) != 0 && FIXED_END < b ==> forall|j: int, y: u64|
            0 <= j < m.variable.len() && pa <= y < b ==> #[trigger] maps_at(m, j, y) == maps_at(
                m,
                j,
                pa,
            ),
        syscfg & TOM2_FORCE_WB != 0 ==> (FOUR_GIB <= x) == (FOUR_GIB <= pa) && (x < top_mem2
            & TOM2_ADDR) == (pa < top_mem2 & TOM2_ADDR),
    ensures
        amd_mtrr_memory_type(m, syscfg, top_mem2, x) == amd_mtrr_memory_type(
            m,
            syscfg,
            top_mem2,
            pa,
        ),
{
    let any_x = exists|j: int| 0 <= j < m.variable.len() && #[trigger] maps_at(m, j, x);
    let any_pa = exists|j: int| 0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa);
    lemma_tom2(m, syscfg, top_mem2, x, any_x);
    lemma_tom2(m, syscfg, top_mem2, pa, any_pa);
    if m.def_type & (1u64 << 11) != 0 && pa >= FOUR_GIB && syscfg & TOM2_FORCE_WB != 0 {
        if any_x {
            let j = choose|j: int| 0 <= j < m.variable.len() && #[trigger] maps_at(m, j, x);
            assert(maps_at(m, j, x) == maps_at(m, j, pa));
        }
        if any_pa {
            let j = choose|j: int| 0 <= j < m.variable.len() && #[trigger] maps_at(m, j, pa);
            assert(maps_at(m, j, x) == maps_at(m, j, pa));
        }
        assert(any_x == any_pa);
    }
}

} // verus!
