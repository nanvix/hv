// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a child's address space translates, and its invariant.

use vstd::prelude::*;

use super::*;
use crate::root::GPA_END;
use hv_paging::ept::Attrs;
use hv_paging::format::MAX_PHYS;
use hv_paging::table::Leaf;

verus! {

/// The attributes of a child's page with `rights`: write-back, with IPAT set unless the child's
/// PAT applies.
pub open spec fn attrs(rights: Rights, guest_pat: bool) -> Attrs {
    Attrs {
        read: rights.read,
        write: rights.write,
        execute: rights.execute,
        memtype: 6,
        ipat: !guest_pat,
    }
}

/// The number of 4 KiB frames below 2^`maxphyaddr`.
pub open spec fn frames_below(maxphyaddr: u64) -> nat {
    ((1u64 << maxphyaddr) / 0x1000) as nat
}

/// The guest frame that holds `gpa`.
pub open spec fn gfn(gpa: u64) -> nat {
    (gpa / 0x1000) as nat
}

/// The page that maps `gpa` in the EPT of an address space that translates `pages`.
pub open spec fn leaf(pages: Map<nat, Page>, guest_pat: bool, gpa: u64) -> Option<Leaf<Attrs>> {
    let g = gfn(gpa);
    if pages.contains_key(g) {
        Some(
            Leaf {
                addr: (pages[g].frame * 0x1000) as u64,
                level: 1,
                attrs: attrs(pages[g].rights, guest_pat),
            },
        )
    } else {
        None
    }
}

impl<M: TableMem> ChildEpt<M> {
    /// The translations, by guest frame.
    pub open(super) spec fn view(&self) -> Map<nat, Page> {
        self.pages@
    }

    /// The frames that hold the tables.
    pub open(super) spec fn tables(&self) -> Set<u64> {
        self.table.frames()
    }

    /// The physical address of the root table.
    pub open(super) spec fn spec_root(&self) -> u64 {
        self.table.spec_root()
    }

    /// The end of the host frames that the address space may map.
    pub open(super) spec fn max_frame(&self) -> nat {
        self.table.spec_max_phys() as nat / 0x1000
    }

    /// Whether the child's PAT applies to its pages.
    pub open(super) spec fn spec_guest_pat(&self) -> bool {
        self.guest_pat
    }

    /// `self` has the same root table, bound on host frames, and memory types as `other`.
    pub open spec fn same(&self, other: &Self) -> bool {
        &&& self.spec_root() == other.spec_root()
        &&& self.max_frame() == other.max_frame()
        &&& self.spec_guest_pat() == other.spec_guest_pat()
    }

    /// The invariant: the tables are a pruned 4-level EPT with 4 KiB pages only, below
    /// 2^MAXPHYADDR, and every guest-physical address below `GPA_END` maps to its guest frame's
    /// host frame, with its rights, or nowhere if the frame isn't mapped.
    pub open(super) spec fn wf(&self) -> bool {
        &&& self.table.wf()
        &&& self.table.pruned()
        &&& self.table.spec_levels() == 4
        &&& self.table.spec_max_leaf() == 1
        &&& self.table.spec_max_phys() <= MAX_PHYS
        &&& forall|g: nat| #[trigger]
            self.pages@.contains_key(g) ==> {
                &&& g < MAX_GFN
                &&& self.pages@[g].frame < self.max_frame()
                &&& self.pages@[g].rights.read
            }
        &&& forall|gpa: u64|
            gpa < GPA_END ==> #[trigger] self.table@(gpa) == leaf(self.pages@, self.guest_pat, gpa)
    }
}

} // verus!
