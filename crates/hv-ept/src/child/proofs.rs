// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the children's address spaces.

use vstd::prelude::*;

use super::spec::*;
use super::*;
use crate::root::GPA_END;
use crate::root::proofs::lemma_same_frame;
use hv_hwspec::table::table_index;
use hv_paging::format::MAX_PHYS;
use hv_paging::table::spec::same_page;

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

impl<M: TableMem> ChildEpt<M> {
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
}

} // verus!
