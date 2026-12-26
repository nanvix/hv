// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How what hv takes from the IVRS grows with each definition block.

use super::spec::*;
use super::*;

verus! {

/// Block `i` adds what it describes, if anything, to what the ones before it give.
pub(super) proof fn lemma_next(
    blocks: Seq<Block>,
    i: int,
    kind: u8,
    info: u32,
    iommus: Seq<Iommu>,
    ivmds: Seq<Reserved>,
)
    requires
        0 <= i < blocks.len(),
        gives(blocks.take(i), kind, info, iommus, ivmds),
    ensures
        gives(
            blocks.take(i + 1),
            kind,
            info,
            match iommu(blocks[i], kind, info) {
                Some(iommu) => iommus.push(iommu),
                None => iommus,
            },
            match ivmd(blocks[i]) {
                Some(ivmd) => ivmds.push(ivmd),
                None => ivmds,
            },
        ),
{
    assert(blocks.take(i + 1).drop_last() =~= blocks.take(i));
    assert forall|iommu: Iommu| #[trigger] iommus.push(iommu) == iommus + seq![iommu] by {
        assert(iommus.push(iommu) =~= iommus + seq![iommu]);
    }
    assert forall|ivmd: Reserved| #[trigger] ivmds.push(ivmd) == ivmds + seq![ivmd] by {
        assert(ivmds.push(ivmd) =~= ivmds + seq![ivmd]);
    }
}

} // verus!
