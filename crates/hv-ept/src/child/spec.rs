// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a child's address space translates, and its invariant.

use vstd::prelude::*;

use super::*;
use crate::root::GPA_END;
use hv_hwspec::addr::frame_number;
use hv_hwspec::ept::{EptTranslation, ept_phys_addr};
use hv_hwspec::table::table_index;
use hv_paging::format::{MAX_PHYS, page_size};
use hv_paging::nested::{MemType, Nested};
use hv_paging::table::Leaf;
use hv_paging::table::spec::{disciplined, translates, walk};

verus! {

/// The attributes of a child's page with `rights` in format `F`: write-back, with the child's PAT
/// combining with it if `guest_pat` (EPT: IPAT clear), and marked if the page belongs to a large
/// page.
pub open spec fn attrs<F: Nested>(rights: Rights, guest_pat: bool, mark: bool) -> F::Attrs {
    F::page(rights, MemType::WriteBack, guest_pat, mark)
}

/// The number of 4 KiB frames below 2^`maxphyaddr`.
pub open spec fn frames_below(maxphyaddr: u64) -> nat {
    ((1u64 << maxphyaddr) / 0x1000) as nat
}

/// The guest frame that holds `gpa`.
pub open spec fn gfn(gpa: u64) -> nat {
    (gpa / 0x1000) as nat
}

/// The first guest frame of the large page that would hold guest frame `g`.
pub open spec fn large_base(g: nat) -> nat {
    (g - g % 512) as nat
}

/// The 512 guest frames of the large page from guest frame `base`.
pub open spec fn large_range(base: nat) -> Set<nat> {
    Set::<nat>::range(base, base + 512)
}

/// The translations of the large page from guest frame `base` to the host frames from `frame`,
/// with `rights`, frame by frame.
pub open spec fn large_pages(base: nat, frame: nat, rights: Rights) -> Map<nat, Page> {
    Map::new(large_range(base), |g: nat| Page { frame: (frame + g - base) as nat, rights })
}

/// The page that maps `gpa` in the tables, of format `F`, of an address space that translates
/// `pages`, by large pages from the guest frames `large` and by 4 KiB pages elsewhere. A large page
/// is one 2 MiB leaf if `large_leaves`, and otherwise 512 4 KiB leaves, which one table holds;
/// either way, its leaves are marked, with its rights.
pub open spec fn leaf<F: Nested>(
    pages: Map<nat, Page>,
    large: Set<nat>,
    large_leaves: bool,
    guest_pat: bool,
    gpa: u64,
) -> Option<Leaf<F::Attrs>> {
    let g = gfn(gpa);
    let b = large_base(g);
    if large.contains(b) && large_leaves {
        Some(
            Leaf {
                addr: (pages[b].frame * 0x1000) as u64,
                level: 2,
                attrs: attrs::<F>(pages[b].rights, guest_pat, true),
            },
        )
    } else if large.contains(b) {
        Some(
            Leaf {
                addr: (pages[g].frame * 0x1000) as u64,
                level: 1,
                attrs: attrs::<F>(pages[b].rights, guest_pat, true),
            },
        )
    } else if pages.contains_key(g) {
        Some(
            Leaf {
                addr: (pages[g].frame * 0x1000) as u64,
                level: 1,
                attrs: attrs::<F>(pages[g].rights, guest_pat, false),
            },
        )
    } else {
        None
    }
}

/// Whether history `new` extends history `old` with memories that each translate every
/// guest-physical address below `GPA_END`, by a walk from `root` of tables of format `F`, as
/// `before` or as `after` does: hardware that walks the tables while they change finds either an
/// address's old translation or its new one.
pub open spec fn old_or_new<F: Nested>(
    old: Seq<Map<u64, Seq<u64>>>,
    new: Seq<Map<u64, Seq<u64>>>,
    root: u64,
    before: spec_fn(u64) -> Option<Leaf<F::Attrs>>,
    after: spec_fn(u64) -> Option<Leaf<F::Attrs>>,
) -> bool {
    &&& old.len() <= new.len()
    &&& forall|k: int| 0 <= k < old.len() ==> #[trigger] new[k] == old[k]
    &&& forall|k: int, gpa: u64|
        old.len() <= k < new.len() && gpa < GPA_END ==> #[trigger] walk::<F>(new[k], root, 4, gpa)
            == before(gpa) || walk::<F>(new[k], root, 4, gpa) == after(gpa)
}

/// The page that `leaf`, which the walk of guest frame `g`'s address finds in tables of format
/// `F`, maps `g` to: the host frame of `g` in the leaf's page, with the leaf's rights. A 2 MiB leaf
/// covers 512 frames and a 1 GiB one 0x4_0000, which the root's tables may have.
pub open spec fn page_of<F: Nested>(leaf: Leaf<F::Attrs>, g: nat) -> Page {
    Page {
        frame: (leaf.addr / 0x1000) as nat + (if leaf.level == 2 {
            g % 512
        } else if leaf.level == 3 {
            g % 0x4_0000
        } else {
            0
        }),
        rights: F::rights(leaf.attrs),
    }
}

/// The page that translation `t`, which a processor caches for `gpa`, maps `gpa`'s guest frame
/// to: the host frame that holds `gpa`'s address in `t`'s page, with `t`'s permissions.
pub open spec fn cached_page(t: EptTranslation, gpa: u64) -> Page {
    Page {
        frame: frame_number(ept_phys_addr(t, gpa)) as nat,
        rights: Rights { read: t.perms.read, write: t.perms.write, execute: t.perms.execute },
    }
}

/// What memory `m` of a child's tables, of format `F`, translates each guest frame below `MAX_GFN`
/// to, by a walk from `root`: what a processor that walks that memory may cache.
pub open spec fn translations<F: Nested>(m: Map<u64, Seq<u64>>, root: u64) -> Map<nat, Page> {
    Map::new(
        Set::<nat>::range(0, MAX_GFN as nat).filter(
            |g: nat| walk::<F>(m, root, 4, (g * 0x1000) as u64) is Some,
        ),
        |g: nat| page_of::<F>(walk::<F>(m, root, 4, (g * 0x1000) as u64)->0, g),
    )
}

/// `mem` gave each entry of `loads`, the record of a walk of `gpa` that takes no lock: one entry
/// per level, from level 4 down, each with the table that holds it. `loads[k]` has the entry that
/// `gpa` selects at level `4 - k`, so the record can't hold two loads of one level's entry, which
/// another processor may have changed in between.
pub open spec fn given<L: Load>(mem: &L, gpa: u64, loads: Seq<(u64, u64)>) -> bool {
    &&& loads.len() <= 4
    &&& forall|k: int|
        0 <= k < loads.len() ==> mem.gave(
            (loads[k].0 + 8 * table_index(gpa, (4 - k) as nat)) as u64,
            #[trigger] loads[k].1,
        )
}

/// Entry `entry` of a table at `level` references the table at `table`.
pub open spec fn references<F: Nested>(entry: u64, level: nat, table: u64) -> bool {
    F::interp(entry, level) == (Entry::<F::Attrs>::Table { addr: table })
}

/// The record `loads` starts in the root table at `root`, and goes on in the table that each entry
/// references. Two levels may select the same index, so without this, the record could hold two
/// loads of one entry as two levels' entries. With it, that takes a table that references itself,
/// and hv's tables, which each have one level, never do.
pub open spec fn chained<F: Nested>(root: u64, loads: Seq<(u64, u64)>) -> bool {
    &&& loads.len() > 0 ==> loads[0].0 == root
    &&& forall|k: int|
        0 <= k && k + 1 < loads.len() ==> references::<F>(
            #[trigger] loads[k].1,
            (4 - k) as nat,
            loads[k + 1].0,
        )
}

/// Tables `m` hold each entry that a walk of `gpa` loaded, where it loaded it ([`given`]).
pub open spec fn holds(m: Map<u64, Seq<u64>>, gpa: u64, loads: Seq<(u64, u64)>) -> bool {
    forall|k: int|
        0 <= k < loads.len() ==> m[loads[k].0][table_index(gpa, (4 - k) as nat) as int]
            == #[trigger] loads[k].1
}

/// The page that maps `gpa` in tables `m`, of format `F`, whose root table is at `root`: none from
/// `GPA_END` on, where 4 levels don't reach.
pub open spec fn page_at<F: Nested>(m: Map<u64, Seq<u64>>, root: u64, gpa: u64) -> Option<
    Leaf<F::Attrs>,
> {
    if gpa < GPA_END {
        walk::<F>(m, root, 4, gpa)
    } else {
        None
    }
}

/// `r` is where `leaf`, the page that maps `gpa`, if one does, translates it: to the address at
/// `gpa`'s offset in the page, with the page's attributes. It says nothing about the address in a
/// page above level 3 or not aligned to its size, which hv's tables never hold (`page_ok`).
pub open spec fn found<A>(leaf: Option<Leaf<A>>, gpa: u64, r: Option<(u64, A)>) -> bool {
    match r {
        Some((pa, attrs)) => {
            &&& leaf is Some
            &&& leaf->0.attrs == attrs
            &&& 1 <= leaf->0.level <= 3 && leaf->0.addr as nat % page_size(leaf->0.level as nat)
                == 0 ==> translates(leaf, gpa, pa as int, attrs)
        },
        None => leaf is None,
    }
}

/// What an access that needs every right in `access` meets where the tables map its address by
/// `leaf`, if they do.
pub open spec fn fault<F: Nested>(leaf: Option<Leaf<F::Attrs>>, access: Rights) -> Fault {
    match leaf {
        Some(leaf) => {
            let rights = F::rights(leaf.attrs);
            if (access.read ==> rights.read) && (access.write ==> rights.write) && (access.execute
                ==> rights.execute) {
                Fault::Allowed
            } else {
                Fault::Denied
            }
        },
        None => Fault::Unmapped,
    }
}

/// Whether memories `new` extend memories `old` with ones whose every translation is one that
/// `before` or `after` holds, guest frame by guest frame.
pub open spec fn old_or_new_pages(
    old: Seq<Map<nat, Page>>,
    new: Seq<Map<nat, Page>>,
    before: Map<nat, Page>,
    after: Map<nat, Page>,
) -> bool {
    &&& old.len() <= new.len()
    &&& forall|k: int| 0 <= k < old.len() ==> #[trigger] new[k] == old[k]
    &&& forall|k: int, g: nat|
        old.len() <= k < new.len() && #[trigger] new[k].contains_key(g) ==> (before.contains_key(g)
            && new[k][g] == before[g]) || (after.contains_key(g) && new[k][g] == after[g])
}

impl<F: Nested, M: TableMem> Child<F, M> {
    /// The translations, by guest frame, those of the large pages included.
    pub open(super) spec fn view(&self) -> Map<nat, Page> {
        self.pages@
    }

    /// The page that maps each guest-physical address below `GPA_END`.
    pub open spec fn leaves(&self) -> spec_fn(u64) -> Option<Leaf<F::Attrs>> {
        |gpa: u64|
            leaf::<F>(
                self.view(),
                self.large(),
                self.spec_large_leaves(),
                self.spec_guest_pat(),
                gpa,
            )
    }

    /// What the memory that holds the tables held after each change so far.
    pub open(super) spec fn history(&self) -> Seq<Map<u64, Seq<u64>>> {
        self.table.history()
    }

    /// What each memory in the history translates each guest frame to.
    pub open spec fn memories(&self) -> Seq<Map<nat, Page>> {
        self.history().map_values(|m: Map<u64, Seq<u64>>| translations::<F>(m, self.spec_root()))
    }

    /// The first guest frames of the large pages.
    pub open(super) spec fn large(&self) -> Set<nat> {
        self.large@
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

    /// The bound below which the tables and the pages lie.
    pub open(super) spec fn spec_max_phys(&self) -> u64 {
        self.table.spec_max_phys()
    }

    /// Whether the history extends `old`'s, and the memories that the tables went through since
    /// `old`'s current one follow one another as hardware that walks the tables meanwhile needs
    /// (T4's O1): see `hv_paging::table::spec::disciplined`.
    pub open spec fn steps_from(&self, old: &Self) -> bool {
        &&& old.history().len() <= self.history().len()
        &&& forall|k: int|
            0 <= k < old.history().len() ==> #[trigger] self.history()[k] == old.history()[k]
        &&& disciplined::<F>(
            self.history(),
            old.history().len() - 1,
            self.spec_root(),
            4,
            2,
            self.spec_max_phys(),
        )
    }

    /// Whether the child's PAT applies to its pages.
    pub open(super) spec fn spec_guest_pat(&self) -> bool {
        self.guest_pat
    }

    /// Whether a large page is one 2 MiB leaf, rather than a table of 512 4 KiB leaves.
    pub open(super) spec fn spec_large_leaves(&self) -> bool {
        self.large_leaves
    }

    /// `self` has the same root table, bound on host frames, memory types, and large pages' form
    /// as `other`.
    pub open spec fn same(&self, other: &Self) -> bool {
        &&& self.spec_root() == other.spec_root()
        &&& self.max_frame() == other.max_frame()
        &&& self.spec_guest_pat() == other.spec_guest_pat()
        &&& self.spec_large_leaves() == other.spec_large_leaves()
    }

    /// The invariant: the tables are pruned 4-level tables of format `F` with 4 KiB and 2 MiB
    /// pages, below 2^MAXPHYADDR, whose pages' types override the child's PAT only if the format
    /// can express that. A large page starts at a multiple of 512 guest frames, and maps them to
    /// as many contiguous host frames from a multiple of 512, with its rights. Every
    /// guest-physical address below `GPA_END` maps to the host frame of its large page or of its
    /// guest frame, with its rights, or nowhere if the frame isn't mapped.
    pub open(super) spec fn wf(&self) -> bool {
        &&& self.table.wf()
        &&& self.table.pruned()
        &&& self.table.synced()
        &&& self.table.spec_levels() == 4
        &&& self.table.spec_max_leaf() == 2
        &&& self.table.spec_max_phys() <= MAX_PHYS
        &&& self.guest_pat || F::overrides_pat()
        &&& forall|g: nat| #[trigger]
            self.pages@.contains_key(g) ==> {
                &&& g < MAX_GFN
                &&& self.pages@[g].frame < self.max_frame()
                &&& self.pages@[g].rights.read
            }
        &&& forall|b: nat| #[trigger]
            self.large@.contains(b) ==> {
                &&& b % 512 == 0
                &&& self.pages@.contains_key(b)
                &&& self.pages@[b].frame % 512 == 0
            }
        &&& forall|g: nat| #[trigger]
            self.large@.contains(large_base(g)) ==> {
                &&& self.pages@.contains_key(g)
                &&& self.pages@[g] == Page {
                    frame: self.pages@[large_base(g)].frame + g % 512,
                    rights: self.pages@[large_base(g)].rights,
                }
            }
        &&& forall|gpa: u64|
            gpa < GPA_END ==> #[trigger] self.table@(gpa) == leaf::<F>(
                self.pages@,
                self.large@,
                self.large_leaves,
                self.guest_pat,
                gpa,
            )
    }
}

} // verus!
