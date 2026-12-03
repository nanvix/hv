// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about ranges of addresses in 4-level tables.

use vstd::prelude::*;

use hv_hwspec::table::table_index;

use super::super::spec::{low, same_page};
use crate::format::page_size;

verus! {

/// For `v` aligned to the pages at `level`, the addresses in the same page as `v` in a 4-level
/// table are those whose walked bits lie in that page, and their offset in the page is the
/// distance of their walked bits from `v`'s.
pub(super) proof fn lemma_page_interval(x: u64, v: u64, level: nat)
    requires
        1 <= level <= 3,
        v as nat % page_size(level) == 0,
    ensures
        same_page(x, v, level, 4) <==> low(v) <= low(x) < low(v) + page_size(level),
        low(v) <= low(x) < low(v) + page_size(level) ==> x as nat % page_size(level) == low(x)
            - low(v),
{
    let m = 0xffff_ffff_ffffu64;
    let (i1, i2, i3, i4) = (
        table_index(x, 1) == table_index(v, 1),
        table_index(x, 2) == table_index(v, 2),
        table_index(x, 3) == table_index(v, 3),
        table_index(x, 4) == table_index(v, 4),
    );
    if level == 1 {
        assert((i1 && i2 && i3 && i4) == ((x & m) / 0x1000 == (v & m) / 0x1000)) by (bit_vector)
            requires
                i1 == ((x >> 12u64) & 0x1ff == (v >> 12u64) & 0x1ff),
                i2 == ((x >> 21u64) & 0x1ff == (v >> 21u64) & 0x1ff),
                i3 == ((x >> 30u64) & 0x1ff == (v >> 30u64) & 0x1ff),
                i4 == ((x >> 39u64) & 0x1ff == (v >> 39u64) & 0x1ff),
                m == 0xffff_ffff_ffffu64,
        ;
        assert(x % 0x1000 == (x & m) % 0x1000 && v % 0x1000 == (v & m) % 0x1000) by (bit_vector)
            requires
                m == 0xffff_ffff_ffffu64,
        ;
    } else if level == 2 {
        assert((i2 && i3 && i4) == ((x & m) / 0x20_0000 == (v & m) / 0x20_0000)) by (bit_vector)
            requires
                i2 == ((x >> 21u64) & 0x1ff == (v >> 21u64) & 0x1ff),
                i3 == ((x >> 30u64) & 0x1ff == (v >> 30u64) & 0x1ff),
                i4 == ((x >> 39u64) & 0x1ff == (v >> 39u64) & 0x1ff),
                m == 0xffff_ffff_ffffu64,
        ;
        assert(x % 0x20_0000 == (x & m) % 0x20_0000 && v % 0x20_0000 == (v & m) % 0x20_0000)
            by (bit_vector)
            requires
                m == 0xffff_ffff_ffffu64,
        ;
    } else {
        assert((i3 && i4) == ((x & m) / 0x4000_0000 == (v & m) / 0x4000_0000)) by (bit_vector)
            requires
                i3 == ((x >> 30u64) & 0x1ff == (v >> 30u64) & 0x1ff),
                i4 == ((x >> 39u64) & 0x1ff == (v >> 39u64) & 0x1ff),
                m == 0xffff_ffff_ffffu64,
        ;
        assert(x % 0x4000_0000 == (x & m) % 0x4000_0000 && v % 0x4000_0000 == (v & m) % 0x4000_0000)
            by (bit_vector)
            requires
                m == 0xffff_ffff_ffffu64,
        ;
    }
    if (i1 || level > 1) && (i2 || level > 2) && i3 && i4 {
        assert forall|l: nat| level <= l <= 4 implies #[trigger] table_index(x, l) == table_index(
            v,
            l,
        ) by {
            assert(l == 1 || l == 2 || l == 3 || l == 4);
        }
    }
    if same_page(x, v, level, 4) {
        assert(table_index(x, 3) == table_index(v, 3));
        assert(table_index(x, 4) == table_index(v, 4));
        if level <= 2 {
            assert(table_index(x, 2) == table_index(v, 2));
        }
        if level <= 1 {
            assert(table_index(x, 1) == table_index(v, 1));
        }
    }
}

/// `va` advanced by `done` 4 KiB pages within the walked bits doesn't overflow, and its walked
/// bits advance by as much.
pub(super) proof fn lemma_advance(va: u64, done: u64)
    requires
        low(va) + done * 0x1000 < 0x1_0000_0000_0000,
    ensures
        va + done * 0x1000 <= u64::MAX,
        low((va + done * 0x1000) as u64) == low(va) + done * 0x1000,
{
    let d = (done * 0x1000) as u64;
    let m = 0xffff_ffff_ffffu64;
    assert(add(va, d) & m == add(va & m, d) && va <= sub(0xffff_ffff_ffff_ffffu64, d))
        by (bit_vector)
        requires
            (va & m) < sub(0x1_0000_0000_0000u64, d),
            d < 0x1_0000_0000_0000u64,
            m == 0xffff_ffff_ffffu64,
    ;
}

/// Addresses whose low bits the checks of `map_range` found clear are aligned to the pages at
/// `level` and below.
pub(super) proof fn lemma_aligned(v: u64, p: u64, level: u64)
    requires
        1 <= level <= 3,
        v % 0x1000 == 0,
        p % 0x1000 == 0,
        level == 2 ==> v & 0x1f_ffff == 0 && p & 0x1f_ffff == 0,
        level == 3 ==> v & 0x3fff_ffff == 0 && p & 0x3fff_ffff == 0,
    ensures
        forall|l: nat|
            1 <= l <= level ==> v as nat % #[trigger] page_size(l) == 0 && p as nat % page_size(l)
                == 0,
{
    if level == 2 {
        assert(v % 0x20_0000 == 0 && p % 0x20_0000 == 0) by (bit_vector)
            requires
                v & 0x1f_ffff == 0 && p & 0x1f_ffff == 0,
        ;
    } else if level == 3 {
        assert(v % 0x4000_0000 == 0 && p % 0x4000_0000 == 0 && v % 0x20_0000 == 0 && p % 0x20_0000
            == 0) by (bit_vector)
            requires
                v & 0x3fff_ffff == 0 && p & 0x3fff_ffff == 0,
        ;
    }
    assert forall|l: nat| 1 <= l <= level implies v as nat % #[trigger] page_size(l) == 0
        && p as nat % page_size(l) == 0 by {
        assert(l == 1 || l == 2 || l == 3);
    }
}

} // verus!
