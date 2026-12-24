// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the children's address spaces.

use vstd::arithmetic::div_mod::{
    lemma_div_multiples_vanish_fancy, lemma_fundamental_div_mod, lemma_mod_breakdown,
    lemma_mod_multiples_basic, lemma_mod_multiples_vanish, lemma_small_mod,
};
use vstd::prelude::*;

use super::spec::*;
use super::*;
use crate::root::GPA_END;
use crate::root::proofs::lemma_same_frame;
use hv_hwspec::bits::mask;
use hv_hwspec::ept::{EptTranslation, ept_phys_addr, eptrta};
use hv_hwspec::table::table_index;
use hv_paging::ept::cache::translated;
use hv_paging::ept::proofs::{lemma_translated_walk, lemma_translation};
use hv_paging::ept::spec::translation;
use hv_paging::format::{Format, MAX_PHYS, page_size};
use hv_paging::table::proofs::lemma_walk_leaf;
use hv_paging::table::spec::{
    disciplined, page_ok, same_page, translates, walk, walk_steps, walk_wf,
};

verus! {

/// 2^MAXPHYADDR is a bound that a page table may have, for every MAXPHYADDR that hv supports.
pub proof fn lemma_frames_below(maxphyaddr: u64)
    requires
        36 <= maxphyaddr <= 52,
    ensures
        1u64 << maxphyaddr <= MAX_PHYS,
{
    assert(1u64 << maxphyaddr <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            36 <= maxphyaddr <= 52,
    ;
}

/// The address of guest frame `gfn` is below `GPA_END`, aligned, and in that frame.
pub proof fn lemma_gpa(gfn: u64)
    requires
        gfn < MAX_GFN,
    ensures
        gfn * 0x1000 < GPA_END,
        (gfn * 0x1000) % 0x1000 == 0,
        spec::gfn((gfn * 0x1000) as u64) == gfn,
{
}

/// The 512 host frames from `frame`, a multiple of 512, below bound `max_phys`, form a large page
/// whose address is aligned for a 2 MiB leaf and for 4 KiB ones.
pub proof fn lemma_large_frame(frame: u64, max_phys: u64)
    requires
        frame % 512 == 0,
        frame + 512 <= max_phys / 0x1000,
    ensures
        frame * 0x1000 + 0x20_0000 <= max_phys,
        (frame * 0x1000) as nat % page_size(2) == 0,
        (frame * 0x1000) as nat % page_size(1) == 0,
{
    let k = frame / 512;
    lemma_fundamental_div_mod(frame as int, 512);
    lemma_fundamental_div_mod(max_phys as int, 0x1000);
    assert(frame * 0x1000 == k * 0x20_0000);
    assert(frame * 0x1000 + 0x20_0000 <= 0x1000 * (max_phys / 0x1000));
    lemma_mod_multiples_basic(k as int, 0x20_0000);
    lemma_mod_multiples_basic(frame as int, 0x1000);
}

/// Below `GPA_END`, an address lies in guest frame `gfn` exactly when its walk selects the same
/// entries as the frame's address at every level.
pub proof fn lemma_same_gfn(gpa: u64, gfn: u64)
    requires
        gpa < GPA_END,
        gfn < MAX_GFN,
    ensures
        same_page(gpa, (gfn * 0x1000) as u64, 1, 4) <==> spec::gfn(gpa) == gfn,
{
    lemma_gpa(gfn);
    lemma_same_frame(gpa, (gfn * 0x1000) as u64);
}

/// The large page that would hold guest frame `g` starts at a multiple of 512, at most 511
/// frames before `g`, and below `MAX_GFN` exactly when `g` is. It's the large page from `base`, a
/// multiple of 512, exactly when `g` lies in its 512 frames.
pub proof fn lemma_large_base(g: nat, base: nat)
    requires
        base % 512 == 0,
    ensures
        large_base(g) % 512 == 0,
        large_base(g) <= g < large_base(g) + 512,
        g - large_base(g) == g % 512,
        g < MAX_GFN <==> large_base(g) < MAX_GFN,
        large_base(g) == base <==> base <= g < base + 512,
{
}

/// Below `GPA_END`, an address lies in the large page from guest frame `gfn`, a multiple of 512,
/// exactly when its walk selects the same entries as the page's address down to level 2.
pub proof fn lemma_same_large(gpa: u64, gfn: u64)
    requires
        gpa < GPA_END,
        gfn < MAX_GFN,
        gfn % 512 == 0,
    ensures
        same_page(gpa, (gfn * 0x1000) as u64, 2, 4) <==> large_base(spec::gfn(gpa)) == gfn,
{
    lemma_gpa(gfn);
    let x = (gfn * 0x1000) as u64;
    lemma_large_base(spec::gfn(gpa), gfn as nat);
    let (i2, i3, i4) = (
        table_index(gpa, 2) == table_index(x, 2),
        table_index(gpa, 3) == table_index(x, 3),
        table_index(gpa, 4) == table_index(x, 4),
    );
    assert((i2 && i3 && i4) == (gpa / 0x20_0000 == x / 0x20_0000)) by (bit_vector)
        requires
            i2 == ((gpa >> 21u64) & 0x1ff == (x >> 21u64) & 0x1ff),
            i3 == ((gpa >> 30u64) & 0x1ff == (x >> 30u64) & 0x1ff),
            i4 == ((gpa >> 39u64) & 0x1ff == (x >> 39u64) & 0x1ff),
            gpa < 0x1_0000_0000_0000,
            x < 0x1_0000_0000_0000,
    ;
    assert(x / 0x20_0000 == gfn / 512);
    assert(gpa / 0x20_0000 == (gpa / 0x1000) / 512);
    if i2 && i3 && i4 {
        assert forall|l: nat| 2 <= l <= 4 implies #[trigger] table_index(gpa, l) == table_index(
            x,
            l,
        ) by {
            assert(l == 2 || l == 3 || l == 4);
        }
    }
    if same_page(gpa, x, 2, 4) {
        assert(table_index(gpa, 2) == table_index(x, 2));
        assert(table_index(gpa, 3) == table_index(x, 3));
        assert(table_index(gpa, 4) == table_index(x, 4));
    }
}

/// A table at level 1 selects the entry of an address's guest frame among the 512 of its large
/// page.
pub proof fn lemma_index_1(gpa: u64)
    ensures
        table_index(gpa, 1) == spec::gfn(gpa) % 512,
{
    assert((gpa >> 12u64) & 0x1ff == (gpa / 0x1000) % 512) by (bit_vector);
}

/// The walk of `va` in a 4-level table selects the same entries as that of its low 48 bits.
proof fn lemma_low_page(va: u64)
    ensures
        va & 0xffff_ffff_ffff < GPA_END,
        same_page(va & 0xffff_ffff_ffff, va, 1, 4),
{
    let x = va & 0xffff_ffff_ffff;
    assert(x < 0x1_0000_0000_0000u64) by (bit_vector)
        requires
            x == va & 0xffff_ffff_ffff,
    ;
    assert((x >> 12u64) & 0x1ff == (va >> 12u64) & 0x1ff && (x >> 21u64) & 0x1ff == (va >> 21u64)
        & 0x1ff && (x >> 30u64) & 0x1ff == (va >> 30u64) & 0x1ff && (x >> 39u64) & 0x1ff == (va
        >> 39u64) & 0x1ff) by (bit_vector)
        requires
            x == va & 0xffff_ffff_ffff,
    ;
    assert forall|l: nat| 1 <= l <= 4 implies #[trigger] table_index(x, l) == table_index(
        va,
        l,
    ) by {
        assert(l == 1 || l == 2 || l == 3 || l == 4);
    }
}

/// Walks of two addresses that select the same entries at every level find the same page.
proof fn lemma_walk_same<F: Format>(m: Map<u64, Seq<u64>>, table: u64, level: nat, va: u64, v: u64)
    requires
        level <= 4,
        same_page(va, v, 1, 4),
    ensures
        walk::<F>(m, table, level, va) == walk::<F>(m, table, level, v),
    decreases level,
{
    if level > 0 {
        assert(table_index(va, level) == table_index(v, level));
        if let Entry::Table { addr } = F::interp(m[table][table_index(va, level) as int], level) {
            lemma_walk_same::<F>(m, addr, (level - 1) as nat, va, v);
        }
    }
}

/// What memory `m` of a child's tables, of format `F`, translates guest frame `gfn(gpa)` to is
/// the page that the walk of `gpa` from `root` finds, if the walk reads only well-formed entries:
/// the frame that holds the address `pa`, at `gpa`'s offset in the page, with the page's rights. A
/// processor's walk of `m` finds that address too (EPT: hv-paging's `lemma_translated_walk`), so
/// each memory of `memories()` holds what a processor translates through it (T4's O1).
pub proof fn lemma_walked<F: Nested>(
    m: Map<u64, Seq<u64>>,
    root: u64,
    gpa: u64,
    pa: int,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk::<F>(m, root, 4, gpa) matches Some(leaf) && translates(
            Some(leaf),
            gpa,
            pa,
            leaf.attrs,
        ),
        walk_wf::<F>(m, root, 4, gpa, max_leaf, max_phys),
        max_leaf <= 3,
        gpa < GPA_END,
    ensures
        translations::<F>(m, root).contains_key(spec::gfn(gpa)),
        translations::<F>(m, root)[spec::gfn(gpa)] == (Page {
            frame: (pa / 0x1000) as nat,
            rights: F::rights(walk::<F>(m, root, 4, gpa)->0.attrs),
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    let g = spec::gfn(gpa);
    let x = (g * 0x1000) as u64;
    lemma_same_gfn(gpa, g as u64);
    lemma_walk_same::<F>(m, root, 4, gpa, x);
    lemma_walk_leaf::<F>(m, root, 4, gpa, max_leaf, max_phys);
    assert(translations::<F>(m, root).contains_key(g));
    let leaf = walk::<F>(m, root, 4, gpa)->0;
    lemma_frame_in_page(leaf.addr, leaf.level, gpa);
}

/// Memory `m` translates `gpa`'s guest frame to nothing if the walk of `gpa` from `root` finds no
/// page.
proof fn lemma_unwalked<F: Nested>(m: Map<u64, Seq<u64>>, root: u64, gpa: u64)
    requires
        walk::<F>(m, root, 4, gpa) is None,
        gpa < GPA_END,
    ensures
        !translations::<F>(m, root).contains_key(spec::gfn(gpa)),
{
    broadcast use vstd::set_lib::range_set_properties;

    let g = spec::gfn(gpa);
    lemma_same_gfn(gpa, g as u64);
    lemma_walk_same::<F>(m, root, 4, gpa, (g * 0x1000) as u64);
}

/// The address at `gpa`'s offset in a page of 4 KiB or 2 MiB at `addr` has `gpa`'s offset in its
/// frame.
proof fn lemma_offset_kept(addr: u64, level: u64, gpa: u64)
    requires
        level == 1 || level == 2,
        addr as nat % page_size(level as nat) == 0,
        addr + page_size(level as nat) <= u64::MAX,
    ensures
        (addr + gpa as nat % page_size(level as nat)) % 0x1000 == gpa % 0x1000,
{
    if level == 1 {
        assert(add(addr, gpa % 0x1000) % 0x1000 == gpa % 0x1000) by (bit_vector)
            requires
                addr % 0x1000 == 0,
        ;
    } else {
        assert(add(addr, gpa % 0x20_0000) % 0x1000 == gpa % 0x1000) by (bit_vector)
            requires
                addr % 0x20_0000 == 0,
        ;
    }
}

/// The frame that holds the address at `gpa`'s offset in the page at `addr`, of `level`, is the
/// page's frame at the offset of `gpa`'s guest frame in the page.
proof fn lemma_frame_in_page(addr: u64, level: u64, gpa: u64)
    requires
        1 <= level <= 3,
        addr as nat % page_size(level as nat) == 0,
    ensures
        (addr + gpa as nat % page_size(level as nat)) / 0x1000 == addr / 0x1000 + if level == 2 {
            spec::gfn(gpa) % 512
        } else if level == 3 {
            spec::gfn(gpa) % 0x4_0000
        } else {
            0
        },
{
    let (k, o) = (addr as int / 0x1000, gpa as int % 0x1000);
    lemma_fundamental_div_mod(addr as int, 0x1000);
    if level == 1 {
        assert(addr + gpa as nat % page_size(1) == 0x1000 * k + o);
        lemma_div_multiples_vanish_fancy(k, o, 0x1000);
    } else if level == 2 {
        lemma_mod_breakdown(addr as int, 0x1000, 512);
        lemma_mod_breakdown(gpa as int, 0x1000, 512);
        let m = (gpa as int / 0x1000) % 512;
        assert(addr + gpa as nat % page_size(2) == 0x1000 * (k + m) + o);
        lemma_div_multiples_vanish_fancy(k + m, o, 0x1000);
    } else {
        lemma_mod_breakdown(addr as int, 0x1000, 0x4_0000);
        lemma_mod_breakdown(gpa as int, 0x1000, 0x4_0000);
        let m = (gpa as int / 0x1000) % 0x4_0000;
        assert(addr + gpa as nat % page_size(3) == 0x1000 * (k + m) + o);
        lemma_div_multiples_vanish_fancy(k + m, o, 0x1000);
    }
}

/// A walk of `gpa` that loads its next level's entry, `entry` of the table at `table`, still has
/// its record ([`given`]). Tables that hold it hold what the walk loaded before, and that entry.
pub(super) proof fn lemma_given_push<L: Load>(
    mem: &L,
    gpa: u64,
    loads: Seq<(u64, u64)>,
    table: u64,
    entry: u64,
)
    requires
        given(mem, gpa, loads),
        loads.len() < 4,
        mem.gave((table + 8 * table_index(gpa, (4 - loads.len()) as nat)) as u64, entry),
    ensures
        given(mem, gpa, loads.push((table, entry))),
        forall|m: Map<u64, Seq<u64>>| #[trigger]
            holds(m, gpa, loads.push((table, entry))) ==> holds(m, gpa, loads)
                && m[table][table_index(gpa, (4 - loads.len()) as nat) as int] == entry,
{
    let all = loads.push((table, entry));
    assert forall|k: int| 0 <= k < all.len() implies mem.gave(
        (all[k].0 + 8 * table_index(gpa, (4 - k) as nat)) as u64,
        #[trigger] all[k].1,
    ) by {
        if k < loads.len() {
            assert(all[k] == loads[k]);
        }
    }
    assert forall|m: Map<u64, Seq<u64>>| #[trigger] holds(m, gpa, all) implies holds(m, gpa, loads)
        && m[table][table_index(gpa, (4 - loads.len()) as nat) as int] == entry by {
        assert(all[loads.len() as int].1 == entry);
        assert forall|k: int| 0 <= k < loads.len() implies m[loads[k].0][table_index(
            gpa,
            (4 - k) as nat,
        ) as int] == #[trigger] loads[k].1 by {
            assert(all[k] == loads[k]);
        }
    }
}

/// A walk that goes on in the table at `table`, which is the root table if it has loaded nothing
/// yet, and otherwise the one that its last entry references, still has a chain for its record
/// ([`chained`]) once it loads an entry there.
pub(super) proof fn lemma_chained_push<F: Nested>(
    root: u64,
    loads: Seq<(u64, u64)>,
    table: u64,
    entry: u64,
)
    requires
        chained::<F>(root, loads),
        loads.len() == 0 ==> table == root,
        loads.len() > 0 ==> references::<F>(loads.last().1, (5 - loads.len()) as nat, table),
    ensures
        chained::<F>(root, loads.push((table, entry))),
{
    let all = loads.push((table, entry));
    assert forall|k: int| 0 <= k && k + 1 < all.len() implies references::<F>(
        #[trigger] all[k].1,
        (4 - k) as nat,
        all[k + 1].0,
    ) by {
        assert(all[k] == loads[k]);
        if k + 1 < loads.len() {
            assert(all[k + 1] == loads[k + 1]);
        }
    }
}

/// In a page at `addr`, aligned to its size, the bits of `gpa` within the page, set in the page's
/// address, add `gpa`'s offset in the page to it.
pub(super) proof fn lemma_in_page(addr: u64, gpa: u64)
    ensures
        addr as nat % page_size(1) == 0 ==> addr | (gpa & 0xfff) == addr + gpa as nat % page_size(
            1,
        ),
        addr as nat % page_size(2) == 0 ==> addr | (gpa & 0x1f_ffff) == addr + gpa as nat
            % page_size(2),
        addr as nat % page_size(3) == 0 ==> addr | (gpa & 0x3fff_ffff) == addr + gpa as nat
            % page_size(3),
{
    assert(addr % 0x1000 == 0 ==> addr <= addr | (gpa & 0xfff) && sub(addr | (gpa & 0xfff), addr)
        == gpa % 0x1000) by (bit_vector);
    assert(addr % 0x20_0000 == 0 ==> addr <= addr | (gpa & 0x1f_ffff) && sub(
        addr | (gpa & 0x1f_ffff),
        addr,
    ) == gpa % 0x20_0000) by (bit_vector);
    assert(addr % 0x4000_0000 == 0 ==> addr <= addr | (gpa & 0x3fff_ffff) && sub(
        addr | (gpa & 0x3fff_ffff),
        addr,
    ) == gpa % 0x4000_0000) by (bit_vector);
}

/// What a processor caches of a memory of the EPT is what `translations` says that the memory
/// translates. If a walk of memory `m` from the root that `eptp` locates translates `gpa` to `t`,
/// reading only well-formed entries, then `m` translates `gpa`'s guest frame to
/// `cached_page(t, gpa)`. hv-paging's `ept::cache` puts what processors may translate with what
/// they cache of an EPT within such translations (`translated`) of its memories since their
/// flush (T4's O1), and `memories()` holds each memory's `translations`. `gpa` is below 2^52, as
/// guest-physical addresses architecturally are. It's EPT's processor step
/// (`lemma_translated_walk`), then the format's walk (`lemma_walked`).
pub proof fn lemma_translated(
    m: Map<u64, Seq<u64>>,
    eptp: u64,
    gpa: u64,
    t: EptTranslation,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        translated(m, eptp, gpa, t),
        walk_wf::<Ept>(m, eptrta(eptp), 4, gpa, max_leaf, max_phys),
        max_leaf <= 3,
        max_phys <= MAX_PHYS,
        gpa < 0x10_0000_0000_0000,
    ensures
        gpa < GPA_END,
        translations::<Ept>(m, eptrta(eptp)).contains_key(spec::gfn(gpa)),
        translations::<Ept>(m, eptrta(eptp))[spec::gfn(gpa)] == cached_page(t, gpa),
{
    lemma_translated_walk(m, eptp, gpa, t, max_leaf, max_phys);
    let pa = ept_phys_addr(t, gpa);
    lemma_walked::<Ept>(m, eptrta(eptp), gpa, pa as int, max_leaf, max_phys);
    assert(pa >> 12u64 == pa / 0x1000) by (bit_vector);
}

/// A change that writes the tables once takes each translation from its old value to its new
/// one.
pub(super) proof fn lemma_one_write<F: Nested, M: TableMem>(
    old: PageTable<F, M>,
    new: PageTable<F, M>,
)
    requires
        new.history() == old.history().push(new.contents()),
        new.spec_root() == old.spec_root(),
        new.spec_levels() == 4,
    ensures
        old_or_new::<F>(old.history(), new.history(), old.spec_root(), old@, new@),
{
    assert forall|k: int, x: u64|
        old.history().len() <= k < new.history().len() && x < GPA_END implies #[trigger] walk::<F>(
        new.history()[k],
        old.spec_root(),
        4,
        x,
    ) == old@(x) || walk::<F>(new.history()[k], old.spec_root(), 4, x) == new@(x) by {
        assert(new@(x) == walk::<F>(new.contents(), new.spec_root(), new.spec_levels() as nat, x));
    }
}

/// A change whose memories each translate as before until one write leaves the new tables takes
/// each translation from its old value to its new one.
pub(super) proof fn lemma_walk_steps<F: Nested, M: TableMem>(
    old: PageTable<F, M>,
    new: PageTable<F, M>,
)
    requires
        walk_steps::<F>(
            old.history(),
            new.history(),
            old.spec_root(),
            old.spec_levels() as nat,
            old@,
            new.contents(),
        ),
        new.spec_root() == old.spec_root(),
        old.spec_levels() == 4,
        new.spec_levels() == 4,
    ensures
        old_or_new::<F>(old.history(), new.history(), old.spec_root(), old@, new@),
{
    assert forall|k: int| 0 <= k < old.history().len() implies #[trigger] new.history()[k]
        == old.history()[k] by {
        assert(new.history().subrange(0, old.history().len() as int)[k] == new.history()[k]);
    }
    assert forall|k: int, x: u64|
        old.history().len() <= k < new.history().len() && x < GPA_END implies #[trigger] walk::<F>(
        new.history()[k],
        old.spec_root(),
        4,
        x,
    ) == old@(x) || walk::<F>(new.history()[k], old.spec_root(), 4, x) == new@(x) by {
        assert(new@(x) == walk::<F>(new.contents(), new.spec_root(), new.spec_levels() as nat, x));
    }
}

/// Pruning after a change keeps every translation, so the change still takes each one from its
/// old value to its new one.
pub(super) proof fn lemma_then_prune<F: Nested, M: TableMem>(
    old: PageTable<F, M>,
    mid: PageTable<F, M>,
    new: PageTable<F, M>,
)
    requires
        old_or_new::<F>(old.history(), mid.history(), old.spec_root(), old@, mid@),
        mid.spec_root() == old.spec_root(),
        mid.spec_levels() == 4,
        mid.history().len() <= new.history().len(),
        forall|k: int|
            0 <= k < mid.history().len() ==> #[trigger] new.history()[k] == mid.history()[k],
        forall|k: int, v: u64|
            mid.history().len() <= k < new.history().len() ==> #[trigger] walk::<F>(
                new.history()[k],
                mid.spec_root(),
                mid.spec_levels() as nat,
                v,
            ) == mid@(v),
        forall|v: u64| #[trigger] new@(v) == mid@(v),
    ensures
        old_or_new::<F>(old.history(), new.history(), old.spec_root(), old@, new@),
{
    assert forall|k: int, x: u64|
        old.history().len() <= k < new.history().len() && x < GPA_END implies #[trigger] walk::<F>(
        new.history()[k],
        old.spec_root(),
        4,
        x,
    ) == old@(x) || walk::<F>(new.history()[k], old.spec_root(), 4, x) == new@(x) by {
        assert(new@(x) == mid@(x));
        if k < mid.history().len() {
            assert(new.history()[k] == mid.history()[k]);
        }
    }
}

/// Two changes in a row, from pages `a` through `b` to `c`, go from old to new as one when `b` is
/// `a` or `c`: as when a change keeps the pages.
pub proof fn lemma_old_or_new_pages_chain(
    m0: Seq<Map<nat, Page>>,
    m1: Seq<Map<nat, Page>>,
    m2: Seq<Map<nat, Page>>,
    a: Map<nat, Page>,
    b: Map<nat, Page>,
    c: Map<nat, Page>,
)
    requires
        old_or_new_pages(m0, m1, a, b),
        old_or_new_pages(m1, m2, b, c),
        b == a || b == c,
    ensures
        old_or_new_pages(m0, m2, a, c),
{
    assert forall|k: int, g: nat|
        m0.len() <= k < m2.len() && #[trigger] m2[k].contains_key(g) implies (a.contains_key(g)
        && m2[k][g] == a[g]) || (c.contains_key(g) && m2[k][g] == c[g]) by {
        if k < m1.len() {
            assert(m2[k] == m1[k]);
        }
    }
}

impl<F: Nested, M: TableMem> Child<F, M> {
    /// What the tables went through, translation by translation, the address space went through:
    /// below `GPA_END`, its tables translate as its pages say. Guest frame by guest frame, each
    /// memory then translates as the address space did or does.
    pub(super) proof fn lemma_old_or_new(&self, old: &Self)
        requires
            old.wf(),
            self.wf(),
            self.spec_root() == old.spec_root(),
            old_or_new::<F>(
                old.table.history(),
                self.table.history(),
                old.table.spec_root(),
                old.table@,
                self.table@,
            ),
        ensures
            old_or_new::<F>(
                old.history(),
                self.history(),
                old.spec_root(),
                old.leaves(),
                self.leaves(),
            ),
            old_or_new_pages(old.memories(), self.memories(), old.view(), self.view()),
    {
        broadcast use vstd::set_lib::range_set_properties;

        assert forall|k: int, x: u64|
            old.history().len() <= k < self.history().len() && x
                < GPA_END implies #[trigger] walk::<F>(self.history()[k], old.spec_root(), 4, x)
            == old.leaves()(x) || walk::<F>(self.history()[k], old.spec_root(), 4, x)
            == self.leaves()(x) by {
            assert(old.table@(x) == old.leaves()(x));
            assert(self.table@(x) == self.leaves()(x));
        }
        let root = old.spec_root();
        assert forall|k: int| 0 <= k < old.memories().len() implies #[trigger] self.memories()[k]
            == old.memories()[k] by {
            assert(self.history()[k] == old.history()[k]);
        }
        assert forall|k: int, g: nat|
            old.memories().len() <= k < self.memories().len()
                && #[trigger] self.memories()[k].contains_key(g) implies (old.view().contains_key(g)
            && self.memories()[k][g] == old.view()[g]) || (self.view().contains_key(g)
            && self.memories()[k][g] == self.view()[g]) by {
            let x = (g * 0x1000) as u64;
            assert(self.memories()[k] == translations::<F>(self.history()[k], root));
            lemma_gpa(g as u64);
            old.lemma_page_of(g);
            self.lemma_page_of(g);
            assert(walk::<F>(self.history()[k], root, 4, x) == old.leaves()(x) || walk::<F>(
                self.history()[k],
                root,
                4,
                x,
            ) == self.leaves()(x));
        }
    }

    /// Below `MAX_GFN`, the walk of a guest frame's address finds a page exactly when the address
    /// space maps the frame, and that page maps the frame as the address space does, marked
    /// exactly when a large page maps the frame.
    pub(super) proof fn lemma_page_of(&self, g: nat)
        requires
            self.wf(),
            g < MAX_GFN,
        ensures
            self.leaves()((g * 0x1000) as u64) is Some <==> self.view().contains_key(g),
            self.leaves()((g * 0x1000) as u64) is Some ==> page_of::<F>(
                self.leaves()((g * 0x1000) as u64)->0,
                g,
            ) == self.view()[g],
            self.leaves()((g * 0x1000) as u64) is Some ==> F::mark(
                self.leaves()((g * 0x1000) as u64)->0.attrs,
            ) == self.large().contains(large_base(g)),
    {
        lemma_gpa(g as u64);
        lemma_large_base(g, 0);
        let b = large_base(g);
        if self.large@.contains(b) {
            F::lemma_page(self.pages@[b].rights, MemType::WriteBack, self.guest_pat, true);
        } else if self.pages@.contains_key(g) {
            F::lemma_page(self.pages@[g].rights, MemType::WriteBack, self.guest_pat, false);
        }
    }

    /// The history's last memory is the current one, which translates each guest frame as the
    /// address space does.
    pub proof fn lemma_memories_current(&self)
        requires
            self.wf(),
        ensures
            0 < self.memories().len(),
            self.memories().last() == self.view(),
    {
        broadcast use vstd::set_lib::range_set_properties;

        let root = self.spec_root();
        let m = translations::<F>(self.table.contents(), root);
        assert forall|g: nat| #[trigger] m.contains_key(g) == self.view().contains_key(g) by {
            if g < MAX_GFN {
                let x = (g * 0x1000) as u64;
                lemma_gpa(g as u64);
                self.lemma_page_of(g);
                assert(self.table@(x) == walk::<F>(self.table.contents(), root, 4, x));
            }
        }
        assert forall|g: nat| #[trigger] m.contains_key(g) implies m[g] == self.view()[g] by {
            let x = (g * 0x1000) as u64;
            lemma_gpa(g as u64);
            self.lemma_page_of(g);
            assert(self.table@(x) == walk::<F>(self.table.contents(), root, 4, x));
        }
        assert(m =~= self.view());
        assert(self.memories().last() == translations::<F>(self.history().last(), root));
    }

    /// Where the child's current tables hold what [`lookup_in`] loaded for `gpa` from their root,
    /// its answer `r` is what the address space translates `gpa` to: the address at `gpa`'s offset
    /// in the host frame of `gpa`'s guest frame, with that page's rights, or none if it translates
    /// that guest frame to nothing.
    pub proof fn lemma_lookup_in(&self, gpa: u64, r: Option<(u64, F::Attrs)>)
        requires
            self.wf(),
            gpa < GPA_END,
            found(page_at::<F>(self.history().last(), self.spec_root(), gpa), gpa, r),
        ensures
            match r {
                Some((pa, a)) => {
                    &&& self.view().contains_key(spec::gfn(gpa))
                    &&& self.view()[spec::gfn(gpa)] == (Page {
                        frame: (pa / 0x1000) as nat,
                        rights: F::rights(a),
                    })
                    &&& pa % 0x1000 == gpa % 0x1000
                },
                None => !self.view().contains_key(spec::gfn(gpa)),
            },
    {
        hide(walk);
        hide(spec::translations);

        let (m, root) = (self.table.contents(), self.spec_root());
        self.table.lemma_walk_wf(gpa);
        lemma_walk_leaf::<F>(m, root, 4, gpa, 2, self.spec_max_phys());
        self.lemma_memories_current();
        assert(self.view() == translations::<F>(m, root));
        match r {
            Some((pa, _)) => {
                let leaf = walk::<F>(m, root, 4, gpa)->0;
                lemma_walked::<F>(m, root, gpa, pa as int, 2, self.spec_max_phys());
                lemma_offset_kept(leaf.addr, leaf.level, gpa);
            },
            None => lemma_unwalked::<F>(m, root, gpa),
        }
    }

    /// Where the child's current tables hold what [`fault_in`] loaded for `gpa` from their root,
    /// its answer is what the address space makes of the access: whether it translates `gpa`'s
    /// guest frame, and with every right in `access`.
    pub proof fn lemma_fault_in(&self, gpa: u64, access: Rights)
        requires
            self.wf(),
            gpa < GPA_END,
        ensures
            ({
                let g = spec::gfn(gpa);
                let rights = self.view()[g].rights;
                spec::fault::<F>(page_at::<F>(self.history().last(), self.spec_root(), gpa), access)
                    == if !self.view().contains_key(g) {
                    Fault::Unmapped
                } else if (access.read ==> rights.read) && (access.write ==> rights.write) && (
                access.execute ==> rights.execute) {
                    Fault::Allowed
                } else {
                    Fault::Denied
                }
            }),
    {
        let (m, root) = (self.table.contents(), self.spec_root());
        self.table.lemma_walk_wf(gpa);
        lemma_walk_leaf::<F>(m, root, 4, gpa, 2, self.spec_max_phys());
        let r = match page_at::<F>(m, root, gpa) {
            Some(leaf) => Some(
                ((leaf.addr + gpa as nat % page_size(leaf.level as nat)) as u64, leaf.attrs),
            ),
            None => None,
        };
        self.lemma_lookup_in(gpa, r);
    }

    /// Each memory of the history has its translations in `memories()`, and the walks of the
    /// current memory read only well-formed entries: where the discipline that each call keeps
    /// (`steps_from`) starts, for an address space that no call has changed yet. The root table
    /// is one of the tables.
    pub proof fn lemma_history(&self)
        requires
            self.wf(),
        ensures
            self.memories().len() == self.history().len(),
            disciplined::<F>(
                self.history(),
                self.history().len() - 1,
                self.spec_root(),
                4,
                2,
                self.spec_max_phys(),
            ),
            self.tables().contains(self.spec_root()),
    {
        self.table.lemma_disciplined_start();
        self.table.lemma_root_frame();
    }

    /// The history's last memory holds exactly the tables' frames. So a table that a change gives
    /// back to its allocator is in no memory after it if the changes from there on only lose
    /// frames (`shrinking`).
    pub proof fn lemma_tables(&self)
        requires
            self.wf(),
        ensures
            0 < self.history().len(),
            self.history().last().dom() == self.tables(),
    {
        self.table.lemma_frames();
    }

    /// The EPT maps nothing exactly when the address space translates no guest frame.
    pub(super) proof fn lemma_view_empty(&self)
        requires
            self.wf(),
        ensures
            (forall|va: u64| #[trigger] self.table@(va) is None) == self.view().is_empty(),
    {
        if self.pages@.is_empty() {
            assert forall|va: u64| #[trigger] self.table@(va) is None by {
                let x = va & 0xffff_ffff_ffff;
                lemma_low_page(va);
                if self.table@(va) is Some {
                    self.table.lemma_leaf(va);
                    self.table.lemma_same_leaf(va, x);
                    assert(!self.large@.contains(large_base(gfn(x))));
                    assert(self.table@(x) is None);
                }
            }
        } else {
            let g = choose|g: nat| self.pages@.contains_key(g);
            assert(self.pages@.contains_key(g));
            lemma_gpa(g as u64);
            assert(self.table@((g * 0x1000) as u64) is Some);
        }
    }

    /// An address space that translates nothing holds only its root table, which `destroy` gives
    /// back.
    pub proof fn lemma_empty(&self)
        requires
            self.wf(),
            self.view().is_empty(),
        ensures
            self.tables() == Set::<u64>::empty().insert(self.spec_root()),
            self.large().is_empty(),
    {
        self.lemma_view_empty();
        self.table.lemma_empty();
        assert forall|b: nat| !#[trigger] self.large().contains(b) by {
            if self.large@.contains(b) {
                assert(self.pages@.contains_key(b));
            }
        }
    }

    /// The EPT maps an address in the large page from guest frame `gfn`, a multiple of 512, exactly
    /// when the address space translates one of the page's guest frames.
    pub(super) proof fn lemma_maps_any(&self, gfn: u64)
        requires
            self.wf(),
            gfn % 512 == 0,
            gfn < MAX_GFN,
        ensures
            (exists|v: u64|
                same_page(v, (gfn * 0x1000) as u64, 2, 4) && #[trigger] self.table@(v) is Some) == (
            exists|g: nat|
                large_range(gfn as nat).contains(g) && #[trigger] self.view().contains_key(g)),
    {
        broadcast use vstd::set_lib::range_set_properties;

        let gpa = (gfn * 0x1000) as u64;
        lemma_gpa(gfn);
        if exists|v: u64| same_page(v, gpa, 2, 4) && #[trigger] self.table@(v) is Some {
            let v = choose|v: u64| same_page(v, gpa, 2, 4) && #[trigger] self.table@(v) is Some;
            let x = v & 0xffff_ffff_ffff;
            lemma_low_page(v);
            self.table.lemma_leaf(v);
            self.table.lemma_same_leaf(v, x);
            assert(same_page(x, gpa, 2, 4));
            lemma_same_large(x, gfn);
            let g = spec::gfn(x);
            lemma_large_base(g, gfn as nat);
            assert(large_range(gfn as nat).contains(g) && self.view().contains_key(g));
        }
        if exists|g: nat|
            large_range(gfn as nat).contains(g) && #[trigger] self.view().contains_key(g) {
            let g = choose|g: nat|
                large_range(gfn as nat).contains(g) && #[trigger] self.view().contains_key(g);
            lemma_gpa(g as u64);
            lemma_large_base(g, gfn as nat);
            lemma_same_large((g * 0x1000) as u64, gfn);
            assert(same_page((g * 0x1000) as u64, gpa, 2, 4));
            assert(self.table@((g * 0x1000) as u64) is Some);
        }
    }

    /// Giving the large page from guest frame `gfn` the rights `rights` keeps the invariant, once
    /// the tables translate each of its addresses as before with the page's new attributes, as
    /// one 2 MiB leaf or as 512 4 KiB leaves, and every other address as before.
    // Its own prover: it holds two invariants at once, and in the module's shared prover its
    // check ran past the crate's rlimit under one of the random seeds (smt.random_seed=11).
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_protected_large(&self, pre: &Self, gfn: u64, rights: Rights)
        requires
            pre.wf(),
            pre.large@.contains(gfn as nat),
            rights.read,
            self.table.wf(),
            self.table.pruned(),
            self.table.synced(),
            self.table.same_shape(&pre.table),
            self.guest_pat == pre.guest_pat,
            self.large_leaves == pre.large_leaves,
            self.large@ == pre.large@,
            self.pages@ == pre.pages@.union_prefer_right(
                large_pages(gfn as nat, pre.pages@[gfn as nat].frame, rights),
            ),
            pre.large_leaves ==> forall|x: u64|
                x < GPA_END ==> #[trigger] self.table@(x) == if large_base(spec::gfn(x)) == gfn {
                    Some(
                        Leaf {
                            addr: pre.table@((gfn * 0x1000) as u64)->0.addr,
                            level: 2,
                            attrs: spec::attrs::<F>(rights, pre.guest_pat, true),
                        },
                    )
                } else {
                    pre.table@(x)
                },
            !pre.large_leaves ==> forall|x: u64|
                x < GPA_END ==> #[trigger] self.table@(x) == if large_base(spec::gfn(x)) == gfn {
                    Some(
                        Leaf {
                            addr: pre.table@(x)->0.addr,
                            level: 1,
                            attrs: spec::attrs::<F>(rights, pre.guest_pat, true),
                        },
                    )
                } else {
                    pre.table@(x)
                },
        ensures
            self.wf(),
    {
        assert(pre.pages@.contains_key(gfn as nat));
        lemma_gpa(gfn);
        self.lemma_protected_pages(pre, gfn, rights);
        assert forall|x: u64| x < GPA_END implies #[trigger] self.table@(x) == leaf::<F>(
            self.pages@,
            self.large@,
            self.large_leaves,
            self.guest_pat,
            x,
        ) by {
            self.lemma_protected_leaf(pre, gfn, rights, x);
        }
    }

    /// Giving the large page from guest frame `gfn` the rights `rights` keeps the pages' frames
    /// below the bound, and each large page's frames contiguous, with its rights.
    proof fn lemma_protected_pages(&self, pre: &Self, gfn: u64, rights: Rights)
        requires
            pre.wf(),
            pre.large@.contains(gfn as nat),
            self.max_frame() == pre.max_frame(),
            self.large@ == pre.large@,
            self.pages@ == pre.pages@.union_prefer_right(
                large_pages(gfn as nat, pre.pages@[gfn as nat].frame, rights),
            ),
        ensures
            forall|g: nat| #[trigger]
                self.pages@.contains_key(g) ==> self.pages@[g].frame < self.max_frame(),
            forall|g: nat| #[trigger]
                self.large@.contains(large_base(g)) ==> {
                    &&& self.pages@.contains_key(g)
                    &&& self.pages@[g] == Page {
                        frame: self.pages@[large_base(g)].frame + g % 512,
                        rights: self.pages@[large_base(g)].rights,
                    }
                },
    {
        let pages = large_pages(gfn as nat, pre.pages@[gfn as nat].frame, rights);
        lemma_large_base(gfn as nat, gfn as nat);
        assert forall|g: nat| #[trigger] self.pages@.contains_key(g) implies self.pages@[g].frame
            < self.max_frame() by {
            lemma_large_base(g, gfn as nat);
            if pages.contains_key(g) {
                assert(pre.large@.contains(large_base(g)));
            }
        }
        assert forall|g: nat| #[trigger]
            self.large@.contains(large_base(g)) implies self.pages@.contains_key(g)
            && self.pages@[g] == (Page {
            frame: self.pages@[large_base(g)].frame + g % 512,
            rights: self.pages@[large_base(g)].rights,
        }) by {
            lemma_large_base(g, gfn as nat);
            lemma_large_base(large_base(g), gfn as nat);
        }
    }

    /// Once the large page from guest frame `gfn` has the rights `rights`, the tables translate
    /// `x` as the address space does: with the page's new attributes if the page holds `x`, and as
    /// before otherwise.
    proof fn lemma_protected_leaf(&self, pre: &Self, gfn: u64, rights: Rights, x: u64)
        requires
            pre.wf(),
            pre.large@.contains(gfn as nat),
            x < GPA_END,
            self.guest_pat == pre.guest_pat,
            self.large_leaves == pre.large_leaves,
            self.large@ == pre.large@,
            self.pages@ == pre.pages@.union_prefer_right(
                large_pages(gfn as nat, pre.pages@[gfn as nat].frame, rights),
            ),
            self.table@(x) == if large_base(spec::gfn(x)) == gfn {
                Some(
                    Leaf {
                        addr: pre.table@(
                            if pre.large_leaves {
                                (gfn * 0x1000) as u64
                            } else {
                                x
                            },
                        )->0.addr,
                        level: if pre.large_leaves {
                            2
                        } else {
                            1
                        },
                        attrs: spec::attrs::<F>(rights, pre.guest_pat, true),
                    },
                )
            } else {
                pre.table@(x)
            },
        ensures
            self.table@(x) == leaf::<F>(
                self.pages@,
                self.large@,
                self.large_leaves,
                self.guest_pat,
                x,
            ),
    {
        assert(pre.pages@.contains_key(gfn as nat));
        lemma_gpa(gfn);
        lemma_large_base(gfn as nat, gfn as nat);
        lemma_large_base(spec::gfn(x), gfn as nat);
        lemma_large_base(large_base(spec::gfn(x)), gfn as nat);
        assert(pre.table@(x) == leaf::<F>(
            pre.pages@,
            pre.large@,
            pre.large_leaves,
            pre.guest_pat,
            x,
        ));
        assert(pre.table@((gfn * 0x1000) as u64) == leaf::<F>(
            pre.pages@,
            pre.large@,
            pre.large_leaves,
            pre.guest_pat,
            (gfn * 0x1000) as u64,
        ));
    }

    /// Mapping the 512 guest frames from `gfn`, none of which is mapped, to the 512 host frames
    /// from `frame`, with `rights`, as one large page keeps the invariant, once the tables
    /// translate the page's addresses as one 2 MiB leaf or as 512 4 KiB leaves, and every other
    /// address as before.
    // Its own prover, as `lemma_protected_large` has.
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_mapped_large(&self, pre: &Self, gfn: u64, frame: u64, rights: Rights)
        requires
            pre.wf(),
            gfn % 512 == 0,
            frame % 512 == 0,
            gfn + 512 <= MAX_GFN,
            frame + 512 <= pre.max_frame(),
            forall|g: nat| gfn <= g < gfn + 512 ==> !#[trigger] pre.pages@.contains_key(g),
            rights.read,
            self.table.wf(),
            self.table.pruned(),
            self.table.synced(),
            self.table.same_shape(&pre.table),
            self.guest_pat == pre.guest_pat,
            self.large_leaves == pre.large_leaves,
            self.large@ == pre.large@.insert(gfn as nat),
            self.pages@ == pre.pages@.union_prefer_right(
                large_pages(gfn as nat, frame as nat, rights),
            ),
            pre.large_leaves ==> forall|v: u64| #[trigger]
                self.table@(v) == if same_page(v, (gfn * 0x1000) as u64, 2, 4) {
                    Some(
                        Leaf {
                            addr: (frame * 0x1000) as u64,
                            level: 2,
                            attrs: spec::attrs::<F>(rights, pre.guest_pat, true),
                        },
                    )
                } else {
                    pre.table@(v)
                },
            !pre.large_leaves ==> forall|v: u64| #[trigger]
                self.table@(v) == if same_page(v, (gfn * 0x1000) as u64, 2, 4) {
                    Some(
                        Leaf {
                            addr: ((frame * 0x1000) as u64 + table_index(v, 1) * page_size(
                                1,
                            )) as u64,
                            level: 1,
                            attrs: spec::attrs::<F>(rights, pre.guest_pat, true),
                        },
                    )
                } else {
                    pre.table@(v)
                },
        ensures
            self.wf(),
    {
        lemma_gpa(gfn);
        self.lemma_mapped_pages(pre, gfn, frame, rights);
        assert forall|x: u64| x < GPA_END implies #[trigger] self.table@(x) == leaf::<F>(
            self.pages@,
            self.large@,
            self.large_leaves,
            self.guest_pat,
            x,
        ) by {
            lemma_same_large(x, gfn);
            lemma_index_1(x);
            self.lemma_mapped_leaf(pre, gfn, frame, rights, x);
        }
    }

    /// Mapping the 512 guest frames from `gfn`, none of which is mapped, to the 512 host frames
    /// from `frame`, with `rights`, as one large page keeps the pages below `MAX_GFN`, with read,
    /// and their frames below the bound, and each large page's frames contiguous, with its rights.
    proof fn lemma_mapped_pages(&self, pre: &Self, gfn: u64, frame: u64, rights: Rights)
        requires
            pre.wf(),
            gfn % 512 == 0,
            frame % 512 == 0,
            gfn + 512 <= MAX_GFN,
            frame + 512 <= pre.max_frame(),
            forall|g: nat| gfn <= g < gfn + 512 ==> !#[trigger] pre.pages@.contains_key(g),
            rights.read,
            self.max_frame() == pre.max_frame(),
            self.large@ == pre.large@.insert(gfn as nat),
            self.pages@ == pre.pages@.union_prefer_right(
                large_pages(gfn as nat, frame as nat, rights),
            ),
        ensures
            forall|g: nat| #[trigger]
                self.pages@.contains_key(g) ==> {
                    &&& g < MAX_GFN
                    &&& self.pages@[g].frame < self.max_frame()
                    &&& self.pages@[g].rights.read
                },
            forall|b: nat| #[trigger]
                self.large@.contains(b) ==> {
                    &&& b % 512 == 0
                    &&& self.pages@.contains_key(b)
                    &&& self.pages@[b].frame % 512 == 0
                },
            forall|g: nat| #[trigger]
                self.large@.contains(large_base(g)) ==> {
                    &&& self.pages@.contains_key(g)
                    &&& self.pages@[g] == Page {
                        frame: self.pages@[large_base(g)].frame + g % 512,
                        rights: self.pages@[large_base(g)].rights,
                    }
                },
    {
        assert(!pre.large@.contains(gfn as nat)) by {
            assert(!pre.pages@.contains_key(gfn as nat));
        }
        assert forall|g: nat| #[trigger]
            self.large@.contains(large_base(g)) implies self.pages@.contains_key(g)
            && self.pages@[g] == (Page {
            frame: self.pages@[large_base(g)].frame + g % 512,
            rights: self.pages@[large_base(g)].rights,
        }) by {
            lemma_large_base(g, gfn as nat);
            lemma_large_base(large_base(g), gfn as nat);
        }
    }

    /// Once the large page from guest frame `gfn` maps the 512 host frames from `frame`, with
    /// `rights`, the tables translate `x` as the address space does: by the large page if it
    /// holds `x`, and as before otherwise.
    proof fn lemma_mapped_leaf(&self, pre: &Self, gfn: u64, frame: u64, rights: Rights, x: u64)
        requires
            pre.wf(),
            gfn % 512 == 0,
            gfn + 512 <= MAX_GFN,
            forall|g: nat| gfn <= g < gfn + 512 ==> !#[trigger] pre.pages@.contains_key(g),
            x < GPA_END,
            self.guest_pat == pre.guest_pat,
            self.large_leaves == pre.large_leaves,
            self.large@ == pre.large@.insert(gfn as nat),
            self.pages@ == pre.pages@.union_prefer_right(
                large_pages(gfn as nat, frame as nat, rights),
            ),
            self.table@(x) == if large_base(spec::gfn(x)) == gfn {
                Some(
                    Leaf {
                        addr: (frame * 0x1000 + if pre.large_leaves {
                            0
                        } else {
                            spec::gfn(x) % 512 * 0x1000
                        }) as u64,
                        level: if pre.large_leaves {
                            2
                        } else {
                            1
                        },
                        attrs: spec::attrs::<F>(rights, pre.guest_pat, true),
                    },
                )
            } else {
                pre.table@(x)
            },
        ensures
            self.table@(x) == leaf::<F>(
                self.pages@,
                self.large@,
                self.large_leaves,
                self.guest_pat,
                x,
            ),
    {
        lemma_large_base(spec::gfn(x), gfn as nat);
        lemma_large_base(large_base(spec::gfn(x)), gfn as nat);
        assert(pre.table@(x) == leaf::<F>(
            pre.pages@,
            pre.large@,
            pre.large_leaves,
            pre.guest_pat,
            x,
        ));
    }
}

impl<M: TableMem> ChildEpt<M> {
    /// Hardware translates every guest-physical address alike whichever form the large pages
    /// take: to the same host address, with the same permissions, memory type, and IPAT, whether
    /// a large page is one 2 MiB leaf or a table of 512 4 KiB leaves. Only the size of what a
    /// processor caches differs, and outside large pages, the two forms are the same leaf.
    pub proof fn lemma_backings(&self, gpa: u64)
        requires
            self.wf(),
            gpa < GPA_END,
        ensures
            ({
                let a = leaf::<Ept>(self.view(), self.large(), true, self.spec_guest_pat(), gpa);
                let b = leaf::<Ept>(self.view(), self.large(), false, self.spec_guest_pat(), gpa);
                &&& a is Some <==> b is Some
                &&& a is Some ==> {
                    let (ta, tb) = (translation(a->0), translation(b->0));
                    &&& ept_phys_addr(ta, gpa) == ept_phys_addr(tb, gpa)
                    &&& ta.perms == tb.perms
                    &&& ta.memory_type == tb.memory_type
                    &&& ta.ignore_pat == tb.ignore_pat
                }
            }),
    {
        let g = gfn(gpa);
        let base = large_base(g);
        if self.large@.contains(base) {
            let a = leaf::<Ept>(self.pages@, self.large@, true, self.guest_pat, gpa)->0;
            let b = leaf::<Ept>(self.pages@, self.large@, false, self.guest_pat, gpa)->0;
            let last = (base + 511) as nat;
            lemma_large_base(g, 0);
            lemma_large_base(last, base);
            assert(self.large@.contains(large_base(last)));
            let f = self.pages@[base].frame;
            assert(self.pages@[g].frame == f + g % 512);
            assert(f + 511 < self.max_frame());
            lemma_large_phys(f, gpa);
            lemma_translation(a);
            lemma_translation(b);
        }
    }
}

/// The 2 MiB page at host frame `f`, a multiple of 512, and the 4 KiB page of it that guest frame
/// `gfn(gpa)` is at in its large page lie below `MAX_PHYS`, aligned, and hold `gpa`'s address
/// alike.
proof fn lemma_large_phys(f: nat, gpa: u64)
    requires
        f % 512 == 0,
        f + 512 <= MAX_PHYS / 0x1000,
    ensures
        ({
            let (p, q) = ((f * 0x1000) as u64, ((f + spec::gfn(gpa) % 512) * 0x1000) as u64);
            &&& p == f * 0x1000 && p % 0x20_0000 == 0 && p + 0x20_0000 <= MAX_PHYS
            &&& q == (f + spec::gfn(gpa) % 512) * 0x1000 && q % 0x1000 == 0 && q + 0x1000
                <= MAX_PHYS
            &&& p | (gpa & mask(20, 0)) == q | (gpa & mask(11, 0))
        }),
{
    let (k, j) = (f / 512, spec::gfn(gpa) % 512);
    let (p, q) = ((f * 0x1000) as u64, ((f + j) * 0x1000) as u64);
    lemma_fundamental_div_mod(f as int, 512);
    assert(f * 0x1000 == k * 0x20_0000 && (f + j) * 0x1000 == (512 * k + j) * 0x1000);
    assert(p == f * 0x1000 && q == (f + j) * 0x1000);
    lemma_mod_multiples_basic(k as int, 0x20_0000);
    lemma_mod_multiples_basic((512 * k + j) as int, 0x1000);
    lemma_div_multiples_vanish_fancy(k as int, 0, 0x20_0000);
    lemma_div_multiples_vanish_fancy(k as int, (0x1000 * j) as int, 0x20_0000);
    lemma_div_multiples_vanish_fancy((512 * k + j) as int, 0, 0x1000);
    lemma_mod_multiples_vanish(k as int, j as int, 512);
    lemma_small_mod(j, 512);
    assert(q / 0x20_0000 == p / 0x20_0000 && (q / 0x1000) % 512 == (gpa / 0x1000) % 512);
    assert(mask(20, 0) == (u64::MAX >> 43u64) & (u64::MAX << 0u64));
    assert(mask(11, 0) == (u64::MAX >> 52u64) & (u64::MAX << 0u64));
    assert(p | (gpa & ((u64::MAX >> 43u64) & (u64::MAX << 0u64))) == q | (gpa & ((u64::MAX >> 52u64)
        & (u64::MAX << 0u64)))) by (bit_vector)
        requires
            p % 0x20_0000 == 0,
            q % 0x1000 == 0,
            q / 0x20_0000 == p / 0x20_0000,
            (q / 0x1000) % 512 == (gpa / 0x1000) % 512,
    ;
}

} // verus!
