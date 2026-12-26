// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: which pages the walks find, and how frames and addresses relate.

use hv_hwspec::addr::PageSize;
use hv_hwspec::bits::mask;
use hv_hwspec::table::{level_shift, table_index};
use hv_paging::format::{Entry, Format, page_size};
use hv_paging::mem::{FrameAlloc, TableMem};
use hv_paging::table::spec::{keeps_tables, low, same_page, steps, walk, walk_wf};
use vstd::arithmetic::div_mod::lemma_mod_multiples_basic;
use vstd::prelude::*;

use super::spec::*;
use super::{Domain, IdentityFormat};

verus! {

impl<F: IdentityFormat, M: TableMem, A: FrameAlloc> Domain<F, M, A> {
    /// What `c` keeps of `b`, which keeps this domain's tables, it keeps of this domain.
    pub(crate) proof fn lemma_kept_trans(&self, b: &Self, c: &Self)
        requires
            self.kept_by(b),
            b.kept_by(c),
        ensures
            self.kept_by(c),
    {
        assert forall|va: u64| #[trigger]
            keeps_tables::<F>(self.contents(), c.contents(), self.spec_root(), 4, va) by {
            lemma_keeps_trans::<F>(
                self.contents(),
                b.contents(),
                c.contents(),
                self.spec_root(),
                4,
                va,
            );
        }
    }

    /// Memory `m`, which holds the tables' frames with their entries, keeps the tables on every
    /// walk from the root.
    pub(super) proof fn lemma_held(&self, m: Map<u64, Seq<u64>>)
        requires
            self.wf(),
            self.contents().submap_of(m),
        ensures
            forall|va: u64| #[trigger]
                keeps_tables::<F>(self.contents(), m, self.spec_root(), 4, va),
    {
        assert forall|va: u64| #[trigger]
            keeps_tables::<F>(self.contents(), m, self.spec_root(), 4, va) by {
            self.table.lemma_walk_wf(va);
            lemma_keeps_held::<F>(
                self.contents(),
                m,
                self.spec_root(),
                4,
                va,
                self.spec_max_leaf() as nat,
                self.spec_max_phys(),
            );
        }
    }

    /// No change leaves nothing to account for.
    pub(super) proof fn lemma_written_same(&self, new: &Self)
        requires
            new.history() == self.history(),
        ensures
            self.written(new),
    {
        assert(new.history().subrange(0, self.history().len() as int) =~= self.history());
    }

    /// The memory after none of the writes that took this domain's tables to `new`'s holds this
    /// domain's tables, and after all of them, `new`'s: the history ends with the tables' memory.
    pub(crate) proof fn lemma_written_ends(&self, new: &Self)
        requires
            self.wf(),
            new.wf(),
            self.written(new),
        ensures
            self.after(new, 0) == self.contents(),
            self.after(new, self.writes(new)) == new.contents(),
    {
        if self.writes(new) == 0 {
            assert(new.history() =~= self.history());
        }
    }

    /// The memory after `j` of the writes that took this domain's tables to `new`'s holds the
    /// tables of a domain like this one, which maps only frames that this domain or `new` maps.
    pub(crate) proof fn lemma_after(&self, new: &Self, j: nat) -> (d: Self)
        requires
            self.wf(),
            self.written(new),
            j <= self.writes(new),
        ensures
            self.like(&d),
            d.mapped() <= self.mapped() + new.mapped(),
            d.contents().submap_of(self.after(new, j)),
    {
        if j == 0 {
            *self
        } else {
            let k = self.history().len() + j - 1;
            assert(self.written_at(new, k));
            let (d, e) = choose|d: Self, e: Self| #[trigger] self.write_by(new, k, d, e);
            e
        }
    }

    /// Changes that hold this domain's tables in every memory but the last, which holds `new`'s
    /// (hv-paging's `steps`), are each accounted for: by this domain before and after each but
    /// the last, and by this domain and `new` for the last.
    pub(super) proof fn lemma_written_steps(&self, new: &Self)
        requires
            self.wf(),
            self.like(new),
            self.kept_by(new),
            steps(self.history(), new.history(), self.contents(), new.contents()),
        ensures
            self.written(new),
    {
        let n = self.history().len() as int;
        let last = new.history().len() as int - 1;
        self.lemma_held(self.contents());
        assert(self.kept_by(self));
        assert forall|k: int| n <= k < new.history().len() implies #[trigger] self.written_at(
            new,
            k,
        ) by {
            if k > n {
                assert(self.contents().submap_of(new.history()[k - 1]));
            }
            if k < last {
                assert(self.contents().submap_of(new.history()[k]));
                assert(self.write_by(new, k, *self, *self));
            } else {
                assert(self.write_by(new, k, *self, *new));
            }
        }
    }

    /// Changes from this domain's tables to `b`'s, and then from `b`'s to `c`'s, are accounted
    /// for from this domain's to `c`'s, if `b` is like this domain, maps only frames that it or
    /// `c` maps, and holds the tables that the memory last held.
    pub(super) proof fn lemma_written_trans(&self, b: &Self, c: &Self)
        requires
            self.written(b),
            b.written(c),
            self.like(b),
            b.mapped() <= self.mapped() + c.mapped(),
            self.history().len() < b.history().len() ==> b.history().last() == b.contents(),
            self.history().len() == b.history().len() ==> b.contents() == self.contents(),
        ensures
            self.written(c),
    {
        let n = self.history().len() as int;
        let m = b.history().len() as int;
        assert forall|k: int| 0 <= k < m implies #[trigger] c.history()[k] == b.history()[k] by {
            assert(c.history().subrange(0, m)[k] == c.history()[k]);
        }
        assert forall|k: int| 0 <= k < n implies #[trigger] b.history()[k] == self.history()[k] by {
            assert(b.history().subrange(0, n)[k] == b.history()[k]);
        }
        assert(c.history().subrange(0, n) =~= self.history());
        assert forall|k: int| n <= k < c.history().len() implies #[trigger] self.written_at(
            c,
            k,
        ) by {
            if k < m {
                assert(self.written_at(b, k));
                let (d, e) = choose|d: Self, e: Self| #[trigger] self.write_by(b, k, d, e);
                if k > n {
                    assert(c.history()[k - 1] == b.history()[k - 1]);
                }
                assert(c.history()[k] == b.history()[k]);
                assert(self.write_by(c, k, d, e));
            } else {
                assert(b.written_at(c, k));
                let (d, e) = choose|d: Self, e: Self| #[trigger] b.write_by(c, k, d, e);
                if k == m && n < m {
                    assert(c.history()[m - 1] == b.history()[m - 1]);
                }
                assert(self.write_by(c, k, d, e));
            }
        }
    }
}

/// A walk of `va` that reads well-formed tables `mem` from the table at `table` at `level`
/// reads the same entries in `m`, which holds `mem`'s frames with their entries: `m` keeps
/// `mem`'s tables on it.
pub proof fn lemma_keeps_held<F: Format>(
    mem: Map<u64, Seq<u64>>,
    m: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    va: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<F>(mem, table, level, va, max_leaf, max_phys),
        mem.submap_of(m),
    ensures
        keeps_tables::<F>(mem, m, table, level, va),
    decreases level,
{
    assert(mem.contains_key(table));
    assert(m.contains_key(table) && m[table] == mem[table]);
    if let Entry::Table { addr } = F::interp(mem[table][table_index(va, level) as int], level) {
        lemma_keeps_held::<F>(mem, m, addr, (level - 1) as nat, va, max_leaf, max_phys);
    }
}

/// Tables that `c` keeps of `b`, which keeps them of `a`, `c` keeps of `a`.
pub proof fn lemma_keeps_trans<F: Format>(
    a: Map<u64, Seq<u64>>,
    b: Map<u64, Seq<u64>>,
    c: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    va: u64,
)
    requires
        keeps_tables::<F>(a, b, table, level, va),
        keeps_tables::<F>(b, c, table, level, va),
    ensures
        keeps_tables::<F>(a, c, table, level, va),
    decreases level,
{
    if level > 0 {
        if let Entry::Table { addr } = F::interp(a[table][table_index(va, level) as int], level) {
            lemma_keeps_trans::<F>(a, b, c, addr, (level - 1) as nat, va);
        }
    }
}

/// A walk from a table at `level`, 4 or below, finds pages at `level` or below.
pub proof fn lemma_walk_level<F: Format>(mem: Map<u64, Seq<u64>>, table: u64, level: nat, va: u64)
    requires
        level <= 4,
        walk::<F>(mem, table, level, va) is Some,
    ensures
        1 <= walk::<F>(mem, table, level, va)->0.level <= level,
    decreases level,
{
    if let Entry::Table { addr } = F::interp(mem[table][table_index(va, level) as int], level) {
        lemma_walk_level::<F>(mem, addr, (level - 1) as nat, va);
    }
}

/// Addresses that select the same entries at `l` and above find the same page, if the walk of
/// `w` finds one at `l` or above; and the same result, whatever it is, if `l` is 1.
pub proof fn lemma_walk_page<F: Format>(
    mem: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    v: u64,
    w: u64,
    l: nat,
)
    requires
        1 <= l <= level <= 4,
        forall|k: nat| l <= k <= level ==> #[trigger] table_index(v, k) == table_index(w, k),
        l == 1 || (walk::<F>(mem, table, level, w) matches Some(leaf) && leaf.level >= l),
    ensures
        walk::<F>(mem, table, level, v) == walk::<F>(mem, table, level, w),
    decreases level,
{
    assert(table_index(v, level) == table_index(w, level));
    if let Entry::Table { addr } = F::interp(mem[table][table_index(w, level) as int], level) {
        if level - 1 >= l {
            lemma_walk_page::<F>(mem, addr, (level - 1) as nat, v, w, l);
        } else if l > 1 {
            lemma_walk_level::<F>(mem, addr, (level - 1) as nat, w);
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
        frame_addr(f) & 0xfff == 0,
        frame_addr(f) < 0x1_0000_0000_0000,
{
    let a = frame_addr(f);
    assert(a as nat == f * 0x1000);
    lemma_mod_multiples_basic(f as int, 0x1000);
    assert(a % 0x1000 == 0);
    assert(a & 0xffff_ffff_ffffu64 == a && a & 0xfff == 0) by (bit_vector)
        requires
            a < 0x1_0000_0000_0000u64,
            a % 0x1000 == 0,
    ;
}

/// The bits of `v` that select its entries at levels 1 to 4 are those of `w`.
proof fn lemma_same_entries(v: u64, w: u64)
    requires
        same_page(v, w, 1, 4),
    ensures
        (v >> 12) & 0x1ff == (w >> 12) & 0x1ff,
        (v >> 21) & 0x1ff == (w >> 21) & 0x1ff,
        (v >> 30) & 0x1ff == (w >> 30) & 0x1ff,
        (v >> 39) & 0x1ff == (w >> 39) & 0x1ff,
{
    assert(table_index(v, 1) == table_index(w, 1) && table_index(v, 2) == table_index(w, 2));
    assert(table_index(v, 3) == table_index(w, 3) && table_index(v, 4) == table_index(w, 4));
}

/// Distinct frames below 2^48 select distinct 4 KiB pages.
pub proof fn lemma_distinct(f: nat, g: nat)
    requires
        f < FRAMES,
        g < FRAMES,
        f != g,
    ensures
        !same_page(frame_addr(f), frame_addr(g), 1, 4),
{
    lemma_frame_addr(f);
    lemma_frame_addr(g);
    let a = frame_addr(f);
    let b = frame_addr(g);
    if same_page(a, b, 1, 4) {
        lemma_same_entries(a, b);
        assert(a == b) by (bit_vector)
            requires
                (a >> 12) & 0x1ff == (b >> 12) & 0x1ff,
                (a >> 21) & 0x1ff == (b >> 21) & 0x1ff,
                (a >> 30) & 0x1ff == (b >> 30) & 0x1ff,
                (a >> 39) & 0x1ff == (b >> 39) & 0x1ff,
                a & 0xfff == 0,
                b & 0xfff == 0,
                a < 0x1_0000_0000_0000u64,
                b < 0x1_0000_0000_0000u64,
        ;
    }
}

/// A 4 KiB page at `va`, below 2^48, holds each address `v` of its page at `v`.
pub proof fn lemma_page(va: u64, v: u64)
    requires
        va & 0xfff == 0,
        va < 0x1_0000_0000_0000,
        same_page(v, va, 1, 4),
    ensures
        va as nat + v as nat % page_size(1) == low(v),
{
    lemma_same_entries(v, va);
    assert(va + v % 0x1000 == v & 0xffff_ffff_ffffu64) by (bit_vector)
        requires
            (v >> 12) & 0x1ff == (va >> 12) & 0x1ff,
            (v >> 21) & 0x1ff == (va >> 21) & 0x1ff,
            (v >> 30) & 0x1ff == (va >> 30) & 0x1ff,
            (v >> 39) & 0x1ff == (va >> 39) & 0x1ff,
            va & 0xfff == 0,
            va < 0x1_0000_0000_0000u64,
    ;
}

/// Splitting a page at `level`, 2 or 3, at `a`, that holds `va` at `va`, gives pages one level
/// down that hold each address `v` of the page at `v`.
pub proof fn lemma_split(a: u64, va: u64, v: u64, level: nat)
    requires
        2 <= level <= 3,
        a as nat + va as nat % page_size(level) == low(va),
        same_page(v, va, level, 4),
    ensures
        ((a + table_index(v, (level - 1) as nat) * page_size((level - 1) as nat)) as u64) as nat
            + v as nat % page_size((level - 1) as nat) == low(v),
{
    assert(va & 0xffff_ffff_ffffu64 < 0x1_0000_0000_0000u64) by (bit_vector);
    let i = table_index(v, (level - 1) as nat);
    assert(table_index(v, 4) == table_index(va, 4) && table_index(v, 3) == table_index(va, 3));
    if level == 3 {
        assert(i == (v >> 21) & 0x1ff);
        assert((a + va % 0x4000_0000) as u64 == va & 0xffff_ffff_ffffu64);
        assert((a + i * 0x20_0000 + v % 0x20_0000) as u64 == v & 0xffff_ffff_ffffu64)
            by (bit_vector)
            requires
                (a + va % 0x4000_0000) as u64 == va & 0xffff_ffff_ffffu64,
                i == (v >> 21) & 0x1ff,
                (v >> 30) & 0x1ff == (va >> 30) & 0x1ff,
                (v >> 39) & 0x1ff == (va >> 39) & 0x1ff,
        ;
        assert(i < 512) by (bit_vector)
            requires
                i == (v >> 21) & 0x1ff,
        ;
    } else {
        assert(table_index(v, 2) == table_index(va, 2));
        assert(i == (v >> 12) & 0x1ff);
        assert((a + va % 0x20_0000) as u64 == va & 0xffff_ffff_ffffu64);
        assert((a + i * 0x1000 + v % 0x1000) as u64 == v & 0xffff_ffff_ffffu64) by (bit_vector)
            requires
                (a + va % 0x20_0000) as u64 == va & 0xffff_ffff_ffffu64,
                i == (v >> 12) & 0x1ff,
                (v >> 21) & 0x1ff == (va >> 21) & 0x1ff,
                (v >> 30) & 0x1ff == (va >> 30) & 0x1ff,
                (v >> 39) & 0x1ff == (va >> 39) & 0x1ff,
        ;
        assert(i < 512) by (bit_vector)
            requires
                i == (v >> 12) & 0x1ff,
        ;
    }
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
