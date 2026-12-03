// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: which pages the walks find, and how frames and addresses relate.

use hv_hwspec::addr::PageSize;
use hv_hwspec::bits::mask;
use hv_hwspec::table::{level_shift, table_index};
use hv_paging::format::{Entry, page_size};
use hv_paging::table::spec::{low, walk};
use vstd::prelude::*;

use super::spec::*;
use crate::second_stage::SecondStage;
use crate::second_stage::spec::interp;

verus! {

/// A walk from a table at `level` finds pages at `level` or below, and at level 3 or below.
pub proof fn lemma_walk_level(mem: Map<u64, Seq<u64>>, table: u64, level: nat, va: u64)
    requires
        walk::<SecondStage>(mem, table, level, va) is Some,
    ensures
        1 <= walk::<SecondStage>(mem, table, level, va)->0.level <= level,
        walk::<SecondStage>(mem, table, level, va)->0.level <= 3,
    decreases level,
{
    if let Entry::Table { addr } = interp(mem[table][table_index(va, level) as int], level) {
        lemma_walk_level(mem, addr, (level - 1) as nat, va);
    }
}

/// Addresses that select the same entries at `l` and above find the same page, if the walk of
/// `w` finds one at `l` or above; and the same result, whatever it is, if `l` is 1.
pub proof fn lemma_walk_page(
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    v: u64,
    w: u64,
    l: nat,
)
    requires
        1 <= l <= level,
        forall|k: nat| l <= k <= level ==> #[trigger] table_index(v, k) == table_index(w, k),
        l == 1 || (walk::<SecondStage>(mem, table, level, w) matches Some(leaf) && leaf.level >= l),
    ensures
        walk::<SecondStage>(mem, table, level, v) == walk::<SecondStage>(mem, table, level, w),
    decreases level,
{
    assert(table_index(v, level) == table_index(w, level));
    if let Entry::Table { addr } = interp(mem[table][table_index(w, level) as int], level) {
        if level - 1 >= l {
            lemma_walk_page(mem, addr, (level - 1) as nat, v, w, l);
        } else if l > 1 {
            lemma_walk_level(mem, addr, (level - 1) as nat, w);
        }
    }
}

/// The frame of `v`'s address within the 48 bits that the tables walk lies below 2^48, and its
/// address selects the entries that `v` selects.
pub proof fn lemma_frame_of(v: u64)
    ensures
        low(v) / 0x1000 < FRAMES,
        frame_addr(low(v) / 0x1000) == v & 0xffff_ffff_f000u64,
        forall|l: nat|
            1 <= l <= 4 ==> #[trigger] table_index(frame_addr(low(v) / 0x1000), l) == table_index(
                v,
                l,
            ),
{
    let x: u64 = v & 0xffff_ffff_ffffu64;
    assert(x / 0x1000 < 0x10_0000_0000u64 && (x / 0x1000) * 0x1000 == v & 0xffff_ffff_f000u64)
        by (bit_vector)
        requires
            x == v & 0xffff_ffff_ffffu64,
    ;
    let a = v & 0xffff_ffff_f000u64;
    assert(frame_addr(low(v) / 0x1000) == a);
    assert forall|l: nat| 1 <= l <= 4 implies #[trigger] table_index(frame_addr(low(v) / 0x1000), l)
        == table_index(v, l) by {
        let s = level_shift(l);
        assert(s == 12 || s == 21 || s == 30 || s == 39);
        assert((a >> s) & 0x1ff == (v >> s) & 0x1ff) by (bit_vector)
            requires
                a == v & 0xffff_ffff_f000u64,
                s == 12 || s == 21 || s == 30 || s == 39,
        ;
    }
}

/// The address of a frame below 2^48 is the frame's number times 4 KiB, which the tables walk
/// as it is.
pub proof fn lemma_frame_addr(f: nat)
    requires
        f < FRAMES,
    ensures
        frame_addr(f) as nat == f * 0x1000,
        low(frame_addr(f)) == f * 0x1000,
{
    let a = frame_addr(f);
    assert(a as nat == f * 0x1000);
    assert(a & 0xffff_ffff_ffffu64 == a) by (bit_vector)
        requires
            a < 0x1_0000_0000_0000u64,
    ;
}

/// A page that holds `addr` at `addr`'s offset within a page at `level`, plus that offset, is
/// `addr`.
pub proof fn lemma_page_offset(page: u64, addr: u64, level: nat)
    requires
        1 <= level <= 3,
        page as nat + addr as nat % page_size(level) == addr as nat,
    ensures
        page | PageSize::from_level(level).offset(addr) == addr,
{
    if level == 1 {
        assert(mask(11, 0) == (u64::MAX >> 52u64) & (u64::MAX << 0u64));
        assert(page == (addr - addr % 0x1000) as u64);
        assert(page | (addr & ((u64::MAX >> 52u64) & (u64::MAX << 0u64))) == addr) by (bit_vector)
            requires
                page == (addr - addr % 0x1000) as u64,
        ;
    } else if level == 2 {
        assert(mask(20, 0) == (u64::MAX >> 43u64) & (u64::MAX << 0u64));
        assert(page == (addr - addr % 0x20_0000) as u64);
        assert(page | (addr & ((u64::MAX >> 43u64) & (u64::MAX << 0u64))) == addr) by (bit_vector)
            requires
                page == (addr - addr % 0x20_0000) as u64,
        ;
    } else {
        assert(mask(29, 0) == (u64::MAX >> 34u64) & (u64::MAX << 0u64));
        assert(page == (addr - addr % 0x4000_0000) as u64);
        assert(page | (addr & ((u64::MAX >> 34u64) & (u64::MAX << 0u64))) == addr) by (bit_vector)
            requires
                page == (addr - addr % 0x4000_0000) as u64,
        ;
    }
}

} // verus!
