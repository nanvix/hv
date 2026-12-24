// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bringing VT-d up at boot (docs/architecture/boot.md, "VT-d first"). hv builds the identity
//! domain over every frame below a bound except the frames that it keeps, then the root and
//! context tables, which send every requester there, and then takes every unit over with them.
//! The domain uses the largest pages that every unit supports.

use crate::caps::Caps;
use crate::domain::{Domain, IdentityFormat};
use crate::iommu::{self, Iommu};
use crate::regs::{Bus, CAP, ECAP, Status, VER};
use crate::second_stage::SecondStage;
use crate::unit::{self, Unit};
use alloc::vec::Vec;
use hv_mm::table::{FrameTable, Owner};
use hv_paging::mem::{FrameAlloc, TableMem};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(test)]
mod tests;

verus! {

/// The frames from frame `start` up to frame `end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frames {
    pub start: u64,
    pub end: u64,
}

/// What hv gives a unit to take it over: the bus that reaches its registers, an empty memory
/// and a frame for its invalidation queue, and the status word that its waits write.
pub struct Resources<B: Bus, M: TableMem> {
    pub bus: B,
    pub mem: M,
    pub frame: u64,
    pub status: Status,
}

/// Why hv couldn't bring VT-d up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// There is no unit.
    NoUnit,
    /// The host address width isn't 12 to 52 bits.
    AddressWidth,
    /// The bound lies beyond what the domain can map or beyond the frame table, or the frames
    /// that hv keeps aren't sorted, disjoint, nonempty ranges below it.
    Ranges,
    /// A queue frame isn't 4-KByte-aligned, or a status word isn't 4-byte-aligned.
    Resources,
    /// The allocators ran out of frames for tables.
    OutOfMemory,
    /// hv couldn't take over the unit at this index of `units`.
    Unit(usize, unit::Error),
    /// A unit lacks the domain's page sizes, or the domain lies beyond the host address width.
    Unfit,
    /// A unit translates DMA addresses narrower than the frames below the bound: its maximum
    /// guest address width (CAP_REG.MGAW), at most 48 bits through 4-level tables, doesn't cover
    /// them, so devices couldn't reach every frame that the domain maps.
    GuestWidth,
}

/// Whether frame `f` lies in one of the ranges `keep`.
pub open spec fn kept(keep: Seq<Frames>, f: nat) -> bool {
    exists|j: int| #![trigger keep[j]] 0 <= j < keep.len() && keep[j].start <= f < keep[j].end
}

/// Whether the ranges `keep` are nonempty, sorted, disjoint, and below frame `bound`.
pub open spec fn sorted(keep: Seq<Frames>, bound: u64) -> bool {
    &&& forall|j: int|
        #![trigger keep[j]]
        0 <= j < keep.len() ==> keep[j].start < keep[j].end <= bound
    &&& forall|j: int, k: int|
        #![trigger keep[j], keep[k]]
        0 <= j < k < keep.len() ==> keep[j].end <= keep[k].start
}

/// Whether frame `f` is `ones`, the root's page of all ones.
pub open spec fn is_ones(ones: Option<u64>, f: nat) -> bool {
    ones matches Some(o) && o as nat == f
}

/// The frame table's runs of hv's frames below `bound` (`FrameTable::runs`), as the ranges that
/// the identity domain leaves out: they hold every frame of hv's below `bound`, and no other.
pub fn hv_runs(table: &FrameTable, bound: u64) -> (keep: Vec<Frames>)
    requires
        table.wf(),
        bound <= table.spec_frames(),
    ensures
        sorted(keep@, bound),
        forall|f: nat| #[trigger] kept(keep@, f) <==> f < bound && table@[f] == Owner::Hv@,
{
    let runs = table.runs(Owner::Hv, bound);
    let mut keep: Vec<Frames> = Vec::new();
    let mut i: usize = 0;
    while i < runs.len()
        invariant
            i <= runs@.len(),
            hv_mm::table::scan::spec::sorted(runs@, bound as nat),
            keep@.len() == i,
            forall|j: int|
                #![trigger keep@[j]]
                0 <= j < i ==> keep@[j].start == runs@[j].start && keep@[j].end == runs@[j].end(),
        decreases runs@.len() - i,
    {
        let run = runs[i];
        assert(run.end() <= bound);
        keep.push(Frames { start: run.start, end: run.start + run.pages });
        i += 1;
    }
    proof {
        proofs::lemma_frames_of(runs@, keep@, bound);
    }
    keep
}

/// Inserts the range `x`, nonempty and below `bound`, into the ranges `keep`, which are nonempty,
/// sorted, disjoint, and below `bound`, if none of them overlaps it; returns whether it did,
/// leaving `keep` as it was if not.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn insert(keep: &mut Vec<Frames>, x: Frames, bound: u64) -> (ok: bool)
    requires
        sorted(old(keep)@, bound),
        x.start < x.end <= bound,
    ensures
        ok ==> sorted(final(keep)@, bound),
        ok ==> forall|f: nat| #[trigger]
            kept(final(keep)@, f) == (kept(old(keep)@, f) || x.start <= f < x.end),
        !ok ==> final(keep)@ == old(keep)@,
{
    let mut p: usize = 0;
    while p < keep.len() && keep[p].end <= x.start
        invariant
            p <= keep.len(),
            forall|j: int| #![trigger keep@[j]] 0 <= j < p ==> keep@[j].end <= x.start,
        decreases keep.len() - p,
    {
        p += 1;
    }
    if p < keep.len() && keep[p].start < x.end {
        return false;
    }
    let ghost pre = keep@;
    proof {
        assert forall|j: int| #![trigger pre[j]] p <= j < pre.len() implies x.end
            <= pre[j].start by {
            if j > p {
                assert(pre[p as int].end <= pre[j].start);
            }
        }
    }
    keep.insert(p, x);
    proof {
        proofs::lemma_inserted(pre, keep@, p as int, x, bound);
    }
    true
}

/// Brings VT-d up on the units that `units` reach, on a platform whose DMAR reports
/// `haw_field`, the host address width minus one. hv maps, in the empty `domain`, every frame
/// below `bound` but hv's, those that the frame table `table` gives hv (`hv_runs`), and the page of
/// all ones `ones`, if any, which the root's devices mustn't rewrite, each to itself
/// (`map_identity`), and the `Iommu` keeps `bound`. The domain should use the largest
/// pages that every unit supports (`largest_pages`). It builds the root and context tables in
/// `tables_mem`, with frames from the domain's allocator. Then it takes every unit over, so that
/// each translates with them. It checks every unit first (`check`), so that it takes none over if
/// one doesn't fit.
///
/// # Safety
///
/// `Status::new` set each unit's status word up for the waits of the unit's own queue alone,
/// and hv uses it for nothing else, even if VT-d doesn't come up. Every unit reads what the
/// memories hold, each unit's `mem`, `tables_mem`, and the domain's: it snoops, or they flush
/// their writes from the CPU caches, as `VtdMem` does with `flush`. Dropping a unit's `mem`
/// frees no frame that the unit may still fetch: `VtdMem` frees none. The tables that the units
/// walk, in `tables_mem` and in the domain's memory, keep their frames for as long as a unit may
/// walk them, even if VT-d doesn't come up or the `Iommu` is dropped: the domain's allocator
/// doesn't hand such a frame out again.
pub unsafe fn start<B: Bus, M: TableMem, A: FrameAlloc>(
    units: Vec<Resources<B, M>>,
    haw_field: u8,
    domain: Domain<SecondStage, M, A>,
    tables_mem: M,
    table: &FrameTable,
    ones: Option<u64>,
    bound: u64,
) -> (r: Result<Iommu<B, M, A>, Error>)
    requires
        table.wf(),
        domain.wf(),
        domain.mapped() == Set::<nat>::empty(),
        domain.hidden() == Set::<nat>::empty(),
        tables_mem.inv(),
        tables_mem.contents().dom() == Set::<u64>::empty(),
        forall|i: int|
            #![trigger units@[i]]
            0 <= i < units@.len() ==> {
                &&& units@[i].mem.inv()
                &&& units@[i].mem.contents().dom() == Set::<u64>::empty()
            },
    ensures
        r matches Ok(iommu) ==> {
            &&& iommu.wf()
            &&& iommu.units().len() == units@.len()
            &&& iommu.hidden() == Set::<nat>::empty()
            &&& iommu.stale() == Set::<nat>::empty()
            &&& iommu.spec_bound() == bound
            &&& forall|f: nat| #[trigger]
                iommu.mapped().contains(f) <==> f < bound && table@[f] != Owner::Hv@ && !is_ones(
                    ones,
                    f,
                )
        },
{
    let mut units = units;
    let n = units.len();
    let caps = read_caps(units.as_slice(), haw_field);
    check(caps.as_slice(), haw_field, domain.max_phys(), domain.max_leaf(), bound)?;
    let limit = 1u64 << (haw_field as u64 + 1);
    let max_leaf = domain.max_leaf();
    if bound > table.frames() {
        return Err(Error::Ranges);
    }
    let mut keep = hv_runs(table, bound);
    if let Some(o) = ones {
        let below = o < bound;
        if below && !insert(&mut keep, Frames { start: o, end: o + 1 }, bound) {
            return Err(Error::Ranges);
        }
    }
    let mut domain = domain;
    map_identity(&mut domain, keep.as_slice(), bound)?;
    let tables = match domain.context_tables(tables_mem, limit) {
        Ok(tables) => tables,
        Err(_) => return Err(Error::OutOfMemory),
    };
    let mut iommu = Iommu::new(tables, domain, Ghost(limit), bound);
    let root = iommu.root();
    let mut i: usize = 0;
    while i < n
        invariant
            iommu.wf(),
            iommu.units().len() == i,
            units@.len() == n - i,
            iommu.hidden() == Set::<nat>::empty(),
            iommu.stale() == Set::<nat>::empty(),
            iommu.spec_root() == root,
            root & 0xfff == 0,
            iommu.limit() == limit,
            iommu.spec_bound() == bound,
            iommu.max_leaf() == max_leaf,
            forall|f: nat| #[trigger] iommu.mapped().contains(f) <==> f < bound && !kept(keep@, f),
            forall|j: int|
                #![trigger units@[j]]
                0 <= j < units@.len() ==> {
                    &&& units@[j].mem.inv()
                    &&& units@[j].mem.contents().dom() == Set::<u64>::empty()
                },
        decreases n - i,
    {
        let ghost prev = units@;
        let res = units.pop().unwrap();
        proof {
            assert(res == prev[prev.len() - 1]);
            assert forall|j: int| 0 <= j < units@.len() implies #[trigger] units@[j]
                == prev[j] by {}
        }
        let bus = res.bus;
        let mut mem = res.mem;
        let frame = res.frame;
        let status = res.status;
        if frame & 0xfff != 0 || status.addr() & 3 != 0 {
            return Err(Error::Resources);
        }
        proof {
            assert(frame % 0x1000 == 0) by (bit_vector)
                requires
                    frame & 0xfff == 0,
            ;
        }
        mem.adopt(frame);
        // SAFETY: the caller vouches that `Status::new` set the unit's status word up for its
        // own queue alone, and that hv uses it for nothing else; that the unit reads what `mem`
        // holds; and that dropping `mem` frees nothing the unit may fetch. `root` is the root of
        // the complete tables that `iommu` holds, which the unit reads as hv wrote them, and
        // whose frames the caller vouches stay theirs for as long as the unit may walk them.
        let unit = match unsafe { Unit::start(bus, haw_field, mem, frame, status, root) } {
            Ok(unit) => unit,
            // The loop takes the units from the end of `units`.
            Err(e) => return Err(Error::Unit(n - 1 - i, e)),
        };
        if !iommu::check_fits(&unit.caps(), limit, max_leaf) {
            return Err(Error::Unfit);
        }
        iommu.add(unit);
        i += 1;
    }
    Ok(iommu)
}

/// The capabilities of the units that `units` reach, on a platform whose DMAR reports
/// `haw_field`, from their VER_REG, CAP_REG, and ECAP_REG, which `check` and `largest_pages` take.
pub fn read_caps<B: Bus, M: TableMem>(units: &[Resources<B, M>], haw_field: u8) -> (caps: Vec<Caps>)
    ensures
        caps@.len() == units@.len(),
{
    let mut caps: Vec<Caps> = Vec::new();
    let mut i: usize = 0;
    while i < units.len()
        invariant
            i <= units.len(),
            caps@.len() == i,
        decreases units.len() - i,
    {
        let bus = &units[i].bus;
        caps.push(Caps::new(haw_field, bus.read32(VER), bus.read64(CAP), bus.read64(ECAP)));
        i += 1;
    }
    caps
}

/// Checks, before hv takes any unit over, the units whose capabilities are `caps`, on a platform
/// whose DMAR reports `haw_field`, for an identity domain whose tables and pages lie below
/// `max_phys`, with pages of up to `max_leaf` levels, over the frames below `bound`: there is a
/// unit, the host address width is 12 to 52 bits and covers the domain, and each unit supports
/// the domain's tables and pages (`iommu::fits`) and translates DMA to every frame below `bound`,
/// which its maximum guest address width, at most 48 bits through 4-level tables, covers. `start`
/// checks each unit's capabilities again once it has taken the unit over.
pub fn check(caps: &[Caps], haw_field: u8, max_phys: u64, max_leaf: u64, bound: u64) -> (r: Result<
    (),
    Error,
>)
    ensures
        r is Ok ==> {
            &&& caps@.len() > 0
            &&& 11 <= haw_field <= 51
            &&& max_phys <= 1u64 << (haw_field as u64 + 1)
        },
{
    let count = caps.len();
    if count == 0 {
        return Err(Error::NoUnit);
    }
    if haw_field < 11 {
        return Err(Error::AddressWidth);
    }
    if haw_field > 51 {
        return Err(Error::AddressWidth);
    }
    let limit = 1u64 << (haw_field as u64 + 1);
    if max_phys > limit {
        return Err(Error::Unfit);
    }
    let mut i: usize = 0;
    while i < caps.len()
        invariant
            i <= caps.len(),
            caps@.len() > 0,
            11 <= haw_field <= 51,
            limit == 1u64 << (haw_field as u64 + 1),
            max_phys <= limit,
        decreases caps.len() - i,
    {
        if !iommu::check_fits(&caps[i], limit, max_leaf) {
            return Err(Error::Unfit);
        }
        let width = if caps[i].mgaw < 48 {
            caps[i].mgaw
        } else {
            48
        };
        if width < 12 || bound > 1u64 << (width - 12) {
            return Err(Error::GuestWidth);
        }
        i += 1;
    }
    Ok(())
}

/// The levels of the largest pages that every unit whose capabilities are `caps` supports, for
/// the identity domain: 3 with 1-GByte pages, 2 with 2-MByte pages, and 1 with neither.
pub fn largest_pages(caps: &[Caps]) -> (max_leaf: u64)
    ensures
        1 <= max_leaf <= 3,
{
    let mut page_2m = true;
    let mut page_1g = true;
    let mut i: usize = 0;
    while i < caps.len()
        invariant
            i <= caps.len(),
        decreases caps.len() - i,
    {
        page_2m = page_2m && caps[i].page_2m;
        page_1g = page_1g && caps[i].page_1g;
        i += 1;
    }
    if !page_2m {
        1
    } else if !page_1g {
        2
    } else {
        3
    }
}

/// Maps, in the empty `domain`, every frame below `bound` that no range of `keep` holds, each
/// to itself, whatever the domain's table format. If it fails, the domain is unusable.
pub fn map_identity<F: IdentityFormat, M: TableMem, A: FrameAlloc>(
    domain: &mut Domain<F, M, A>,
    keep: &[Frames],
    bound: u64,
) -> (r: Result<(), Error>)
    requires
        old(domain).wf(),
        old(domain).hidden() == Set::<nat>::empty(),
        old(domain).mapped() == Set::<nat>::empty(),
    ensures
        final(domain).spec_root() == old(domain).spec_root(),
        final(domain).spec_max_leaf() == old(domain).spec_max_leaf(),
        final(domain).spec_max_phys() == old(domain).spec_max_phys(),
        final(domain).hidden() == Set::<nat>::empty(),
        final(domain).others() == old(domain).others(),
        r is Ok ==> {
            &&& final(domain).wf()
            &&& forall|f: nat| #[trigger]
                final(domain).mapped().contains(f) <==> f < bound && !kept(keep@, f)
        },
{
    if bound > 0x10_0000_0000 || bound * 0x1000 > domain.max_phys() || !check_ranges(keep, bound) {
        return Err(Error::Ranges);
    }
    let mut next: u64 = 0;
    let mut i: usize = 0;
    while i < keep.len()
        invariant
            domain.wf(),
            domain.hidden() == Set::<nat>::empty(),
            domain.spec_root() == old(domain).spec_root(),
            domain.spec_max_leaf() == old(domain).spec_max_leaf(),
            domain.spec_max_phys() == old(domain).spec_max_phys(),
            domain.others() == old(domain).others(),
            sorted(keep@, bound),
            bound * 0x1000 <= domain.spec_max_phys(),
            i <= keep.len(),
            next <= bound,
            i < keep.len() ==> next <= keep@[i as int].start,
            forall|j: int| #![trigger keep@[j]] 0 <= j < i ==> keep@[j].end <= next,
            forall|f: nat| #[trigger] domain.mapped().contains(f) <==> f < next && !kept(keep@, f),
        decreases keep.len() - i,
    {
        let r = keep[i];
        if r.start > next {
            let mapped = domain.map(next, r.start - next);
            if mapped.is_err() {
                return Err(Error::OutOfMemory);
            }
        }
        proof {
            assert forall|f: nat| #[trigger]
                domain.mapped().contains(f) <==> f < r.end && !kept(keep@, f) by {
                if next <= f < r.start {
                    lemma_gap(keep@, bound, i as int, next as nat, f);
                }
                if r.start <= f < r.end {
                    assert(keep@[i as int].start <= f < keep@[i as int].end);
                }
            }
            if i + 1 < keep.len() {
                assert(keep@[i as int].end <= keep@[i + 1].start);
            }
        }
        next = r.end;
        i += 1;
    }
    if bound > next {
        if domain.map(next, bound - next).is_err() {
            return Err(Error::OutOfMemory);
        }
        proof {
            assert forall|f: nat| #[trigger]
                domain.mapped().contains(f) <==> f < bound && !kept(keep@, f) by {
                if next <= f {
                    lemma_gap(keep@, bound, keep@.len() as int, next as nat, f);
                }
            }
        }
    }
    Ok(())
}

/// Checks that the ranges `keep` are nonempty, sorted, disjoint, and below frame `bound`.
pub(crate) fn check_ranges(keep: &[Frames], bound: u64) -> (ok: bool)
    ensures
        ok == sorted(keep@, bound),
{
    let mut i: usize = 0;
    while i < keep.len()
        invariant
            i <= keep.len(),
            forall|j: int|
                #![trigger keep@[j]]
                0 <= j < i ==> keep@[j].start < keep@[j].end <= bound,
            forall|j: int, k: int|
                #![trigger keep@[j], keep@[k]]
                0 <= j < k < i ==> keep@[j].end <= keep@[k].start,
        decreases keep.len() - i,
    {
        let r = keep[i];
        if r.start >= r.end || r.end > bound {
            return false;
        }
        if i > 0 && keep[i - 1].end > r.start {
            return false;
        }
        proof {
            assert forall|j: int, k: int|
                #![trigger keep@[j], keep@[k]]
                0 <= j < k < i + 1 implies keep@[j].end <= keep@[k].start by {
                if k == i && j + 1 < i {
                    assert(keep@[j].end <= keep@[i - 1].start);
                    assert(keep@[i - 1].start < keep@[i - 1].end);
                }
            }
        }
        i += 1;
    }
    true
}

/// Frame `f`, from `next` on and below where range `i` starts, lies in no range of `keep`, when
/// every range before range `i` ends by `next`.
proof fn lemma_gap(keep: Seq<Frames>, bound: u64, i: int, next: nat, f: nat)
    requires
        sorted(keep, bound),
        0 <= i <= keep.len(),
        forall|j: int| #![trigger keep[j]] 0 <= j < i ==> keep[j].end <= next,
        next <= f,
        i < keep.len() ==> f < keep[i].start,
    ensures
        !kept(keep, f),
{
    if kept(keep, f) {
        let j = choose|j: int|
            #![trigger keep[j]]
            0 <= j < keep.len() && keep[j].start <= f < keep[j].end;
        if j > i {
            assert(keep[i].end <= keep[j].start);
        }
    }
}

} // verus!
