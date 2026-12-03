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
            (forall|va: u64| #[trigger] self.table@(va) is None) == self.pages@.is_empty(),
    {
        if self.pages@.is_empty() {
            assert forall|va: u64| #[trigger] self.table@(va) is None by {
                let x = va & 0xffff_ffff_ffff;
                lemma_low_page(va);
                if self.table@(va) is Some {
                    self.table.lemma_leaf(va);
                    self.table.lemma_same_leaf(va, x);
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
}

} // verus!
