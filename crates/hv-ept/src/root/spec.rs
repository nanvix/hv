// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The runs of frames that the root's identity tables can map, the aliases beside them, and what
//! they map.

use vstd::prelude::*;

use super::*;
use crate::child::spec::translations;
use crate::child::{MAX_GFN, Page, Rights};
use hv_paging::format::page_size;
use hv_paging::mem::TableMem;
use hv_paging::nested::{MemType, Nested};
use hv_paging::table::spec::{disciplined, growing, low, translates};
use hv_paging::table::{Leaf, PageTable};

verus! {

/// The bytes that `pages` 4 KiB pages take.
pub open spec fn size(pages: u64) -> nat {
    (pages * 0x1000) as nat
}

/// Whether hv supports `caps`: a MAXPHYADDR from 13 to 52 bits.
pub open spec fn caps_ok(caps: Caps) -> bool {
    13 <= caps.maxphyaddr <= 52
}

/// The end of the frames that the root's tables map, and that hold them: 2^MAXPHYADDR, but no
/// more than [`GPA_END`], where 4-level nested paging stops.
pub open spec fn max_phys(caps: Caps) -> u64 {
    if caps.maxphyaddr >= 48 {
        GPA_END
    } else {
        1u64 << caps.maxphyaddr
    }
}

/// Whether `t` is the code of a memory type (`MemType::of_code`): UC (0), WC (1), WT (4), WP (5),
/// or WB (6).
pub open spec fn memtype_ok(t: u8) -> bool {
    t == 0 || t == 1 || t == 4 || t == 5 || t == 6
}

/// Whether the root's tables can map `r`, with frames below `max`: its address is aligned, it has
/// frames, they end by `max`, and its memory type is one that MTRRs define.
pub open spec fn run_ok(r: Run, max: u64) -> bool {
    &&& r.start % 0x1000 == 0
    &&& r.pages > 0
    &&& r.start + size(r.pages) <= max
    &&& memtype_ok(r.memtype)
}

/// Whether run `r` ends where run `next` may start, at the earliest.
pub open spec fn sorted(r: Run, next: Run) -> bool {
    r.start + size(r.pages) <= next.start
}

/// Whether the root's tables can map `runs` on a processor with `caps`: every run can be mapped,
/// and the runs are sorted and disjoint.
pub open spec fn valid(runs: Seq<Run>, caps: Caps) -> bool {
    &&& caps_ok(caps)
    &&& forall|k: int| 0 <= k < runs.len() ==> run_ok(#[trigger] runs[k], max_phys(caps))
    &&& forall|k: int| 0 < k < runs.len() ==> sorted(runs[k - 1], #[trigger] runs[k])
}

/// The highest level of the root's tables whose entries map pages: 1 GiB pages if the processor
/// has them and 2 MiB ones, 2 MiB pages if it has those.
pub open spec fn max_leaf(caps: Caps) -> u64 {
    if caps.page_2m && caps.page_1g {
        3
    } else if caps.page_2m {
        2
    } else {
        1
    }
}

/// The memory type whose code is `code`, or UC if `code` names none.
pub open spec fn memtype_of(code: u8) -> MemType {
    match MemType::of_code(code) {
        Some(m) => m,
        None => MemType::Uncacheable,
    }
}

/// The attributes, in format `F`, of the root's mappings with memory type `memtype`: readable,
/// writable, and executable, with the root's PAT combining with the type (EPT: IPAT clear), and
/// unmarked.
pub open spec fn attrs<F: Nested>(memtype: u8) -> F::Attrs {
    F::page(Rights { read: true, write: true, execute: true }, memtype_of(memtype), true, false)
}

/// The attributes, in format `F`, of the root's aliases: readable only, UC, with the root's PAT
/// combining with the type (EPT: IPAT clear), and unmarked. The root's PAT may make an alias WC,
/// which is harmless for a page that nothing writes. Under NPT, "not executable" is NX, which takes
/// effect with the host's EFER.NXE, as for every page of hv's that NPT marks so (hv-hwspec's
/// `NptCaps::nxe`); the rights themselves are `lemma_alias_attrs`'.
pub open spec fn alias_attrs<F: Nested>() -> F::Attrs {
    F::page(Rights { read: true, write: false, execute: false }, MemType::Uncacheable, true, false)
}

/// Whether `gpa` is the address of one of the frames of `r`.
pub open spec fn in_run(r: Run, gpa: u64) -> bool {
    r.start <= gpa < r.start + size(r.pages)
}

/// Whether the root's tables can map alias `a` beside `runs`, with frames below `max`: its page
/// and its target are aligned frames below `max`, outside every run, so that no page of the root
/// reaches a frame that it may deposit through an alias, nor loses its own to one.
pub open spec fn alias_ok(a: Alias, runs: Seq<Run>, max: u64) -> bool {
    &&& a.page % 0x1000 == 0
    &&& a.page + 0x1000 <= max
    &&& a.target % 0x1000 == 0
    &&& a.target + 0x1000 <= max
    &&& forall|k: int|
        0 <= k < runs.len() ==> !in_run(#[trigger] runs[k], a.page) && !in_run(runs[k], a.target)
}

/// Whether the root's tables can map `aliases` beside `runs` on a processor with `caps`: every
/// alias can be mapped, and no two share a page.
pub open spec fn aliases_ok(aliases: Seq<Alias>, runs: Seq<Run>, caps: Caps) -> bool {
    &&& forall|i: int|
        0 <= i < aliases.len() ==> alias_ok(#[trigger] aliases[i], runs, max_phys(caps))
    &&& forall|i: int, j: int|
        0 <= i < j < aliases.len() ==> #[trigger] aliases[i].page != #[trigger] aliases[j].page
}

/// The targets of `aliases`, by page.
pub open spec fn alias_map(aliases: Seq<Alias>) -> IMap<u64, u64> {
    IMap::new(
        |p: u64| exists|i: int| 0 <= i < aliases.len() && #[trigger] aliases[i].page == p,
        |p: u64|
            aliases[choose|i: int|
                0 <= i < aliases.len() && #[trigger] aliases[i].page == p].target,
    )
}

/// Whether `view`, the view of the root's tables of format `F`, maps the frames of `runs` and
/// nothing else: each guest-physical address of a run's frame onto itself, with the run's
/// attributes, and no other address below `GPA_END`.
pub open spec fn identity<F: Nested>(
    view: spec_fn(u64) -> Option<Leaf<F::Attrs>>,
    runs: Seq<Run>,
) -> bool {
    &&& forall|k: int, gpa: u64|
        #![trigger runs[k], view(gpa)]
        0 <= k < runs.len() && in_run(runs[k], gpa) ==> translates(
            view(gpa),
            gpa,
            gpa as int,
            attrs::<F>(runs[k].memtype),
        )
    &&& forall|gpa: u64|
        #![trigger view(gpa)]
        gpa < GPA_END && (forall|k: int| 0 <= k < runs.len() ==> !in_run(#[trigger] runs[k], gpa))
            ==> view(gpa) is None
}

/// Whether the walked bits of `x` fall in those of the `pages` frames from `start`.
pub open spec fn in_low(start: u64, pages: u64, x: u64) -> bool {
    low(start) <= low(x) < low(start) + size(pages)
}

/// Whether the walked bits of `x` fall in those of one of the first `k` runs.
pub open spec fn covered(runs: Seq<Run>, k: int, x: u64) -> bool {
    exists|c: int| #![trigger runs[c]] 0 <= c < k && in_low(runs[c].start, runs[c].pages, x)
}

/// `identity` for the first `k` runs, in terms of the walked bits of addresses: what `build`
/// keeps as it maps the runs one after the other.
pub open spec fn mapped<F: Nested>(
    view: spec_fn(u64) -> Option<Leaf<F::Attrs>>,
    runs: Seq<Run>,
    k: int,
) -> bool {
    &&& forall|c: int, x: u64|
        #![trigger runs[c], view(x)]
        0 <= c < k && in_low(runs[c].start, runs[c].pages, x) ==> translates(
            view(x),
            x,
            runs[c].start + (low(x) - low(runs[c].start)),
            attrs::<F>(runs[c].memtype),
        )
    &&& forall|x: u64| #![trigger view(x)] !covered(runs, k, x) ==> view(x) is None
}

/// The frame that holds `gpa`.
pub open spec fn page(gpa: u64) -> u64 {
    (gpa - gpa % 0x1000) as u64
}

/// The memory types of the frames of `runs`, by frame.
pub open spec fn run_types(runs: Seq<Run>) -> IMap<u64, u8> {
    IMap::new(
        |f: u64|
            f % 0x1000 == 0 && exists|k: int| 0 <= k < runs.len() && in_run(#[trigger] runs[k], f),
        |f: u64| runs[choose|k: int| 0 <= k < runs.len() && in_run(#[trigger] runs[k], f)].memtype,
    )
}

/// `identity` for `runs`, with the first `i` of `aliases` mapped too, each as a 4 KiB page onto
/// its target: what `Root::new` keeps as it maps the aliases one after the other.
pub open spec fn aliased<F: Nested>(
    view: spec_fn(u64) -> Option<Leaf<F::Attrs>>,
    runs: Seq<Run>,
    aliases: Seq<Alias>,
    i: int,
) -> bool {
    &&& forall|k: int, gpa: u64|
        #![trigger runs[k], view(gpa)]
        0 <= k < runs.len() && in_run(runs[k], gpa) ==> translates(
            view(gpa),
            gpa,
            gpa as int,
            attrs::<F>(runs[k].memtype),
        )
    &&& forall|j: int, gpa: u64|
        #![trigger aliases[j], view(gpa)]
        0 <= j < i && page(gpa) == aliases[j].page ==> view(gpa) == Some(
            Leaf { addr: aliases[j].target, level: 1, attrs: alias_attrs::<F>() },
        )
    &&& forall|gpa: u64|
        #![trigger view(gpa)]
        gpa < GPA_END && (forall|k: int| 0 <= k < runs.len() ==> !in_run(#[trigger] runs[k], gpa))
            && (forall|j: int| 0 <= j < i ==> #[trigger] aliases[j].page != page(gpa)) ==> view(
            gpa,
        ) is None
}

/// Whether `leaf`, the page that maps `gpa` in the root's tables of format `F`, is what the root's
/// frames say: the identity with the frame's memory type if the root reaches the frame (it's in
/// `types` and not `hidden`); the alias's target, as a 4 KiB page readable only, if the frame is
/// an alias's page (`aliases`); and nothing otherwise.
pub open spec fn reaches<F: Nested>(
    leaf: Option<Leaf<F::Attrs>>,
    types: IMap<u64, u8>,
    hidden: Set<u64>,
    aliases: IMap<u64, u64>,
    gpa: u64,
) -> bool {
    let f = page(gpa);
    if types.contains_key(f) && !hidden.contains(f) {
        translates(leaf, gpa, gpa as int, attrs::<F>(types[f]))
    } else if aliases.contains_key(f) {
        leaf == Some(Leaf { addr: aliases[f], level: 1, attrs: alias_attrs::<F>() })
    } else {
        leaf is None
    }
}

/// `types` with the memory type of `run` for its frames below `upto`: what retyping `run` has
/// done when it reaches `upto`.
pub open spec fn retyped(types: IMap<u64, u8>, run: Run, upto: u64) -> IMap<u64, u8> {
    IMap::new(
        |f: u64| types.contains_key(f),
        |f: u64|
            if run.start <= f < upto {
                run.memtype
            } else {
                types[f]
            },
    )
}

/// Whether no page of `view` contains both `b - 1` and `b`: a boundary that pages may end at
/// but not cross.
pub open spec fn clean<A>(view: spec_fn(u64) -> Option<Leaf<A>>, b: u64) -> bool {
    forall|v: u64|
        #![trigger view(v)]
        v < GPA_END && view(v) is Some ==> !(view(v)->0.addr < b < view(v)->0.addr + page_size(
            view(v)->0.level as nat,
        ))
}

impl<F: Nested, M: TableMem> Root<F, M> {
    /// The frames that the root's tables map or hid, by address, with their memory types.
    pub open(super) spec fn types(&self) -> IMap<u64, u8> {
        self.types@
    }

    /// The frames that it hid: the deposited ones, which the root can't reach.
    pub open(super) spec fn hidden(&self) -> Set<u64> {
        self.hidden@
    }

    /// Its aliases: the pages that map other frames, readable only, by page, with their targets.
    pub open(super) spec fn aliases(&self) -> IMap<u64, u64> {
        self.aliases@
    }

    /// The frames that hold its tables.
    pub open(super) spec fn frames(&self) -> Set<u64> {
        self.table.frames()
    }

    /// The tables.
    pub open(super) spec fn table(&self) -> PageTable<F, M> {
        self.table
    }

    /// What the memory that holds the tables held after each change so far.
    pub open(super) spec fn history(&self) -> Seq<Map<u64, Seq<u64>>> {
        self.table.history()
    }

    /// What each memory in the history translates each guest frame to.
    pub open spec fn memories(&self) -> Seq<Map<nat, Page>> {
        self.history().map_values(
            |m: Map<u64, Seq<u64>>| translations::<F>(m, self.table().spec_root()),
        )
    }

    /// Whether the history extends `old`'s, and the memories that the tables went through since
    /// `old`'s current one follow one another as hardware that walks the tables meanwhile needs
    /// (T4's O1): see `hv_paging::table::spec::disciplined`. They also only gain frames
    /// (`growing`), since the root never gives a table up, so its changes drop none.
    pub open spec fn steps_from(&self, old: &Self) -> bool {
        &&& old.history().len() <= self.history().len()
        &&& forall|k: int|
            0 <= k < old.history().len() ==> #[trigger] self.history()[k] == old.history()[k]
        &&& disciplined::<F>(
            self.history(),
            old.history().len() - 1,
            self.table().spec_root(),
            4,
            self.table().spec_max_leaf() as nat,
            self.table().spec_max_phys(),
        )
        &&& growing(self.history(), old.history().len() - 1)
    }

    /// What retyping keeps of `old` (`Root::retype_within`'s loop): the hidden frames, the tables'
    /// shape, root, and frames, every boundary that no page crossed, and the pages; and a history
    /// that extends `old`'s with memories that each translate as `old`'s pages, from `old`'s
    /// current one on as hardware that walks them needs (`steps_from`). It's opaque, so that the
    /// loop's checks don't carry its quantifiers: the `lemma_retype_kept_*` lemmas reveal it.
    #[verifier::opaque]
    pub open(super) spec fn retype_kept(&self, old: &Self) -> bool {
        &&& self.hidden() == old.hidden()
        &&& self.aliases() == old.aliases()
        &&& self.table().same_shape(&old.table())
        &&& self.frames() == old.frames()
        &&& forall|c: u64| clean(old.table()@, c) ==> #[trigger] clean(self.table()@, c)
        &&& self.pages() == old.pages()
        &&& forall|k: int|
            old.history().len() <= k < self.history().len() ==> translations::<F>(
                #[trigger] self.history()[k],
                old.table().spec_root(),
            ) == old.pages()
        &&& self.steps_from(old)
    }

    /// The pages of the root, by guest frame: each frame that it reaches, onto itself, with every
    /// right, and each alias's page, onto its target, readable only. Memory types aren't part of a
    /// translation here.
    pub open spec fn pages(&self) -> Map<nat, Page> {
        Map::new(
            Set::<nat>::range(0, MAX_GFN as nat).filter(
                |g: nat|
                    self.types().contains_key((g * 0x1000) as u64) && !self.hidden().contains(
                        (g * 0x1000) as u64,
                    ) || self.aliases().contains_key((g * 0x1000) as u64),
            ),
            |g: nat|
                if self.aliases().contains_key((g * 0x1000) as u64) {
                    Page {
                        frame: (self.aliases()[(g * 0x1000) as u64] / 0x1000) as nat,
                        rights: Rights { read: true, write: false, execute: false },
                    }
                } else {
                    Page { frame: g, rights: Rights { read: true, write: true, execute: true } }
                },
        )
    }

    /// The invariant: the tables are well-formed 4-level tables of format `F` whose every address
    /// below `GPA_END` `reaches` what the frames say, every hidden frame keeps its slot, so that
    /// it comes back without memory, and every alias's page and target are aligned frames outside
    /// `types`, so that the frames that the root may deposit stay identity-mapped alone.
    pub open(super) spec fn wf(&self) -> bool {
        &&& self.table.wf()
        &&& self.table.spec_levels() == 4
        &&& 1 <= self.table.spec_max_leaf() <= 3
        &&& self.table.spec_max_phys() <= GPA_END
        &&& forall|f: u64| #[trigger]
            self.types@.contains_key(f) ==> {
                &&& f % 0x1000 == 0
                &&& f + 0x1000 <= self.table.spec_max_phys()
                &&& memtype_ok(self.types@[f])
            }
        &&& forall|f: u64| #[trigger] self.hidden@.contains(f) ==> self.types@.contains_key(f)
        &&& forall|p: u64| #[trigger]
            self.aliases@.contains_key(p) ==> {
                &&& p % 0x1000 == 0
                &&& p + 0x1000 <= self.table.spec_max_phys()
                &&& self.aliases@[p] % 0x1000 == 0
                &&& self.aliases@[p] + 0x1000 <= self.table.spec_max_phys()
                &&& !self.types@.contains_key(p)
                &&& !self.types@.contains_key(self.aliases@[p])
            }
        &&& forall|gpa: u64|
            gpa < GPA_END ==> reaches::<F>(
                #[trigger] self.table@(gpa),
                self.types@,
                self.hidden@,
                self.aliases@,
                gpa,
            )
        &&& forall|f: u64| #[trigger] self.hidden@.contains(f) ==> self.table.slot(f, 1)
    }
}

/// An address is 4 KiB aligned when its low 12 bits are clear.
pub proof fn lemma_aligned(x: u64)
    ensures
        (x & 0xfff == 0) == (x % 0x1000 == 0),
{
    assert((x & 0xfff == 0) == (x % 0x1000 == 0)) by (bit_vector);
}

} // verus!
