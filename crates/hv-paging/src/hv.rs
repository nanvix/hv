// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's own page tables (docs/architecture/memory.md): its image at its link addresses, page by
//! page with each section's rights, the other memory that hv maps at fixed addresses, such as
//! stacks with guard pages between them, and a direct map of physical memory. Every mapping is
//! supervisor-only, and none is both writable and executable.

use vstd::prelude::*;

use crate::mem::{FrameAlloc, TableMem};
use crate::table::PageTable;
use crate::x64::{Attrs, X64};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Where hv's direct map starts, in slot 256 of the PML4: physical address `pa` is at
/// `DIRECT_BASE + pa`.
pub const DIRECT_BASE: u64 = 0xffff_8000_0000_0000;

/// Where hv's direct map ends: it covers the first 64 TiB of physical memory.
pub const DIRECT_END: u64 = 0xffff_c000_0000_0000;

/// The value of IA32_PAT that hv runs with, which the memory types of hv's mappings and of NPT's
/// leaves assume. Entries 0 to 3 keep their power-up types: write-back, write-through, UC-, and
/// uncacheable. Entry 4 is write-combining and entry 5 write-protected, where the power-up default
/// repeats the first four, so that an NPT leaf, whose memory type is an entry of the PAT that hv
/// runs with, can take every memory type. hv's own mappings use only entries 0 and 3 ([`Cache`]).
/// hv writes it before it loads its tables.
pub const PAT: u64 = 0x0007_0501_0007_0406;

/// The address of physical address `pa` in hv's direct map.
pub fn direct(pa: u64) -> (va: u64)
    requires
        pa < DIRECT_END - DIRECT_BASE,
    ensures
        va == DIRECT_BASE + pa,
{
    DIRECT_BASE + pa
}

/// What hv may do with a segment's pages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    /// Read and execute: code.
    ReadExecute,
    /// Read only: constants.
    Read,
    /// Read and write, but not execute: data and stacks.
    ReadWrite,
}

/// The memory type of a mapping, through [`PAT`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cache {
    /// Write-back, for RAM: PAT entry 0.
    WriteBack,
    /// Uncacheable, for device memory: PAT entry 3.
    Uncacheable,
}

/// Pages that hv maps at a fixed address: a part of its image, or other memory such as a stack.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Segment {
    /// The address of the first page, 4 KiB aligned.
    pub virt: u64,
    /// The address of the first frame, 4 KiB aligned.
    pub phys: u64,
    /// The number of 4 KiB pages, at least 1.
    pub pages: u64,
    pub access: Access,
    pub cache: Cache,
    /// Whether the translations are global, so that they outlive CR3 loads.
    pub global: bool,
}

/// Frames that hv's direct map covers, read-write and not executable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range {
    /// The address of the first frame, 4 KiB aligned.
    pub phys: u64,
    /// The number of 4 KiB frames, at least 1.
    pub pages: u64,
    pub cache: Cache,
}

/// What hv's tables map: the segments, in any order, and the ranges of the direct map, sorted by
/// address.
pub struct Layout<'a> {
    pub segments: &'a [Segment],
    pub direct: &'a [Range],
}

/// What the processor supports, from CPUID.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Caps {
    /// 1 GiB pages (CPUID.80000001H:EDX.Page1GB\[bit 26\]).
    pub page_1g: bool,
    /// MAXPHYADDR (CPUID.80000008H:EAX\[7:0\]).
    pub maxphyaddr: u64,
}

/// Whether the 4 KiB pages from `a`, `a_pages` of them, and those from `b` are disjoint.
fn apart(a: u64, a_pages: u64, b: u64, b_pages: u64) -> (r: bool)
    requires
        0 < a_pages <= 0x8_0000_0000,
        0 < b_pages <= 0x8_0000_0000,
    ensures
        r == spec::apart(a, a_pages, b, b_pages),
{
    if a <= b {
        b - a >= a_pages * 0x1000
    } else {
        a - b >= b_pages * 0x1000
    }
}

/// Whether hv's tables can map `s`, below `max`.
fn segment_ok(s: &Segment, max: u64) -> (ok: bool)
    ensures
        ok == spec::segment_ok(*s, max),
{
    proof {
        spec::lemma_aligned(s.virt);
        spec::lemma_aligned(s.phys);
    }
    if s.virt & 0xfff != 0 || s.phys & 0xfff != 0 || s.pages == 0 || s.pages > 0x8_0000_0000 {
        return false;
    }
    let size = s.pages * 0x1000;
    let placed = if s.virt < 0x8000_0000_0000 {
        size <= 0x8000_0000_0000 - s.virt
    } else {
        s.virt >= DIRECT_END && size - 1 <= u64::MAX - s.virt
    };
    placed && s.phys < max && size <= max - s.phys
}

/// Whether hv's direct map can cover `r`, below `max`.
fn range_ok(r: &Range, max: u64) -> (ok: bool)
    ensures
        ok == spec::range_ok(*r, max),
{
    proof {
        spec::lemma_aligned(r.phys);
    }
    if r.phys & 0xfff != 0 || r.pages == 0 || r.pages > 0x4_0000_0000 {
        return false;
    }
    let size = r.pages * 0x1000;
    let window = DIRECT_END - DIRECT_BASE;
    r.phys < max && size <= max - r.phys && r.phys < window && size <= window - r.phys
}

/// Whether hv's tables can map `layout` on a processor with `caps`: [`spec::valid`].
pub fn check(layout: &Layout, caps: Caps) -> (ok: bool)
    ensures
        ok == spec::valid(layout.segments@, layout.direct@, caps),
{
    let ghost (segments, ranges) = (layout.segments@, layout.direct@);
    if caps.maxphyaddr < 13 || caps.maxphyaddr > 52 {
        return false;
    }
    let max = 1u64 << caps.maxphyaddr;
    let mut i: usize = 0;
    while i < layout.segments.len()
        invariant
            segments == layout.segments@,
            spec::caps_ok(caps),
            max == spec::max_phys(caps),
            i <= segments.len(),
            forall|a: int| 0 <= a < i ==> spec::segment_ok(#[trigger] segments[a], max),
            forall|a: int, b: int|
                #![trigger segments[a], segments[b]]
                0 <= a < b < i ==> spec::apart(
                    segments[a].virt,
                    segments[a].pages,
                    segments[b].virt,
                    segments[b].pages,
                ),
            forall|a: int, b: int|
                #![trigger segments[a], segments[b]]
                0 <= a < i && 0 <= b < i ==> spec::no_writable_alias(segments[a], segments[b]),
        decreases segments.len() - i,
    {
        let s = &layout.segments[i];
        if !segment_ok(s, max) {
            return false;
        }
        let mut j: usize = 0;
        while j < i
            invariant
                segments == layout.segments@,
                i < segments.len(),
                j <= i,
                *s == segments[i as int],
                forall|a: int| 0 <= a <= i ==> spec::segment_ok(#[trigger] segments[a], max),
                forall|b: int|
                    0 <= b < j ==> spec::apart(
                        #[trigger] segments[b].virt,
                        segments[b].pages,
                        s.virt,
                        s.pages,
                    ),
                forall|b: int|
                    0 <= b < j ==> spec::no_writable_alias(#[trigger] segments[b], *s)
                        && spec::no_writable_alias(*s, segments[b]),
            decreases i - j,
        {
            let t = &layout.segments[j];
            if !apart(t.virt, t.pages, s.virt, s.pages) {
                return false;
            }
            if aliased(t, s) || aliased(s, t) {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    let mut k: usize = 0;
    while k < layout.direct.len()
        invariant
            segments == layout.segments@,
            ranges == layout.direct@,
            spec::caps_ok(caps),
            max == spec::max_phys(caps),
            k <= ranges.len(),
            forall|a: int|
                0 <= a < segments.len() ==> spec::segment_ok(#[trigger] segments[a], max),
            forall|a: int, b: int|
                #![trigger segments[a], segments[b]]
                0 <= a < b < segments.len() ==> spec::apart(
                    segments[a].virt,
                    segments[a].pages,
                    segments[b].virt,
                    segments[b].pages,
                ),
            forall|a: int, b: int|
                #![trigger segments[a], segments[b]]
                0 <= a < segments.len() && 0 <= b < segments.len() ==> spec::no_writable_alias(
                    segments[a],
                    segments[b],
                ),
            forall|c: int| 0 <= c < k ==> spec::range_ok(#[trigger] ranges[c], max),
            forall|c: int| 0 < c < k ==> spec::sorted(ranges[c - 1], #[trigger] ranges[c]),
            forall|a: int, c: int|
                #![trigger segments[a], ranges[c]]
                0 <= a < segments.len() && 0 <= c < k ==> spec::no_direct_alias(
                    segments[a],
                    ranges[c],
                ),
        decreases ranges.len() - k,
    {
        let r = &layout.direct[k];
        if !range_ok(r, max) {
            return false;
        }
        if k > 0 {
            let p = &layout.direct[k - 1];
            if p.phys + p.pages * 0x1000 > r.phys {
                return false;
            }
        }
        let mut i: usize = 0;
        while i < layout.segments.len()
            invariant
                segments == layout.segments@,
                ranges == layout.direct@,
                k < ranges.len(),
                *r == ranges[k as int],
                spec::range_ok(*r, max),
                i <= segments.len(),
                forall|a: int|
                    0 <= a < segments.len() ==> spec::segment_ok(#[trigger] segments[a], max),
                forall|a: int| 0 <= a < i ==> spec::no_direct_alias(#[trigger] segments[a], *r),
            decreases segments.len() - i,
        {
            let s = &layout.segments[i];
            if matches!(s.access, Access::ReadExecute) && !apart(s.phys, s.pages, r.phys, r.pages) {
                return false;
            }
            i += 1;
        }
        k += 1;
    }
    true
}

/// Whether segment `w` is a writable alias of a frame of segment `s`, which is executable.
fn aliased(s: &Segment, w: &Segment) -> (r: bool)
    requires
        0 < s.pages <= 0x8_0000_0000,
        0 < w.pages <= 0x8_0000_0000,
    ensures
        r == !spec::no_writable_alias(*s, *w),
{
    matches!(s.access, Access::ReadExecute) && matches!(w.access, Access::ReadWrite) && !apart(
        s.phys,
        s.pages,
        w.phys,
        w.pages,
    )
}

/// Why `build` failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// `check` rejects the layout.
    InvalidLayout,
    /// The allocator ran out of frames for the tables.
    OutOfMemory,
}

/// The attributes of hv's entries for pages with `access` and `cache`, global if `global`.
fn attrs(access: Access, cache: Cache, global: bool) -> (a: Attrs)
    ensures
        a == spec::attrs(access, cache, global),
{
    Attrs {
        writable: matches!(access, Access::ReadWrite),
        user: false,
        no_execute: !matches!(access, Access::ReadExecute),
        global,
        pat: if matches!(cache, Cache::WriteBack) {
            0
        } else {
            3
        },
    }
}

/// Builds hv's page tables for `layout` in `mem`, which holds no table, with frames from `alloc`:
/// 4-level tables that map exactly the layout ([`spec::maps`]), with 1 GiB pages if `caps` has
/// them and 2 MiB pages wherever the addresses of a segment or range allow. hv loads the root of
/// the tables it returns into CR3. Their frames come from `alloc`, which held none of them before.
pub fn build<M: TableMem, A: FrameAlloc>(layout: &Layout, caps: Caps, mem: M, alloc: &mut A) -> (r:
    Result<PageTable<X64, M>, Error>)
    requires
        mem.inv(),
        mem.contents().dom() =~= Set::<u64>::empty(),
        old(alloc).inv(),
    ensures
        final(alloc).inv(),
        match r {
            Ok(t) => {
                &&& spec::valid(layout.segments@, layout.direct@, caps)
                &&& t.wf()
                &&& t.spec_levels() == 4
                &&& t.spec_max_leaf() == if caps.page_1g {
                    3u64
                } else {
                    2u64
                }
                &&& t.spec_max_phys() == spec::max_phys(caps)
                &&& spec::maps(t@, layout.segments@, layout.direct@)
                &&& t.frames() <= final(alloc).used()
                &&& final(alloc).used().difference(t.frames()) == old(alloc).used()
            },
            Err(Error::InvalidLayout) => !spec::valid(layout.segments@, layout.direct@, caps),
            Err(Error::OutOfMemory) => spec::valid(layout.segments@, layout.direct@, caps),
        },
{
    if !check(layout, caps) {
        return Err(Error::InvalidLayout);
    }
    let ghost (segments, ranges) = (layout.segments@, layout.direct@);
    let max = 1u64 << caps.maxphyaddr;
    proof {
        proofs::lemma_max_phys(caps);
    }
    let max_leaf: u64 = if caps.page_1g {
        3
    } else {
        2
    };
    let mut t = match PageTable::new(mem, alloc, 4, max_leaf, max) {
        Ok(t) => t,
        Err(_) => return Err(Error::OutOfMemory),
    };
    proof {
        assert(alloc.used().difference(t.frames()) =~= old(alloc).used());
    }
    let mut i: usize = 0;
    while i < layout.segments.len()
        invariant
            segments == layout.segments@,
            ranges == layout.direct@,
            spec::valid(segments, ranges, caps),
            max == spec::max_phys(caps),
            max_leaf == if caps.page_1g {
                3u64
            } else {
                2u64
            },
            t.wf(),
            t.spec_levels() == 4,
            t.spec_max_leaf() == max_leaf,
            t.spec_max_phys() == max,
            alloc.inv(),
            t.frames() <= alloc.used(),
            alloc.used().difference(t.frames()) == old(alloc).used(),
            i <= segments.len(),
            spec::mapped(t@, segments, ranges, i as int, 0),
        decreases segments.len() - i,
    {
        let s = &layout.segments[i];
        let ghost pre = t;
        proof {
            proofs::lemma_segment(*s, max);
            proofs::lemma_segment_unmapped(t@, segments, ranges, caps, i as int);
        }
        match t.map_range(alloc, s.virt, s.phys, s.pages, attrs(s.access, s.cache, s.global)) {
            Ok(()) => {},
            Err(_) => return Err(Error::OutOfMemory),
        }
        proof {
            proofs::lemma_map_segment(pre@, t@, segments, ranges, caps, i as int);
        }
        i += 1;
    }
    let mut k: usize = 0;
    while k < layout.direct.len()
        invariant
            segments == layout.segments@,
            ranges == layout.direct@,
            spec::valid(segments, ranges, caps),
            max == spec::max_phys(caps),
            max_leaf == if caps.page_1g {
                3u64
            } else {
                2u64
            },
            t.wf(),
            t.spec_levels() == 4,
            t.spec_max_leaf() == max_leaf,
            t.spec_max_phys() == max,
            alloc.inv(),
            t.frames() <= alloc.used(),
            alloc.used().difference(t.frames()) == old(alloc).used(),
            k <= ranges.len(),
            spec::mapped(t@, segments, ranges, segments.len() as int, k as int),
        decreases ranges.len() - k,
    {
        let r = &layout.direct[k];
        let ghost pre = t;
        proof {
            proofs::lemma_range(*r, max);
            proofs::lemma_range_unmapped(t@, segments, ranges, caps, k as int);
        }
        let va = DIRECT_BASE + r.phys;
        match t.map_range(alloc, va, r.phys, r.pages, attrs(Access::ReadWrite, r.cache, false)) {
            Ok(()) => {},
            Err(_) => return Err(Error::OutOfMemory),
        }
        proof {
            proofs::lemma_map_range(pre@, t@, segments, ranges, caps, k as int);
        }
        k += 1;
    }
    proof {
        proofs::lemma_maps(t@, segments, ranges, caps);
    }
    Ok(t)
}

/// The regions of `span` bytes that the `size` bytes from `virt` reach.
fn reached(virt: u64, size: u64, span: u64) -> (n: u64)
    requires
        0 < size <= 0x8000_0000_0000,
        span == 0x20_0000 || span == 0x4000_0000 || span == 0x80_0000_0000,
    ensures
        n <= 0x800_0000,
{
    (virt % span + size - 1) / span + 1
}

/// A bound on the tables that `map_range` adds to map the `pages` pages from `virt` onto the
/// frames from `phys`: at each level, one for each region of a table's span that the pages reach;
/// but where the addresses allow pages of a table's span, only the two at the ends.
fn tables(virt: u64, phys: u64, pages: u64, page_1g: bool) -> u64
    requires
        0 < pages <= 0x8_0000_0000,
{
    let size = pages * 0x1000;
    let offset = virt.wrapping_sub(phys);
    let pdpts = reached(virt, size, 0x80_0000_0000);
    let pds = reached(virt, size, 0x4000_0000);
    let pds = if page_1g && offset & 0x3fff_ffff == 0 && pds > 2 {
        2
    } else {
        pds
    };
    let pts = reached(virt, size, 0x20_0000);
    let pts = if offset & 0x1f_ffff == 0 && pts > 2 {
        2
    } else {
        pts
    };
    pdpts + pds + pts
}

/// A bound on the frames that `build` takes from its allocator for `layout` on a processor with
/// `caps`, or `None` if `check` rejects the layout. hv sets that many frames aside for its tables
/// before it builds them. Tested rather than verified: `build` with a [`crate::mem::Bump`] of that
/// many frames doesn't run out.
pub fn frames_needed(layout: &Layout, caps: Caps) -> (n: Option<u64>)
    ensures
        n is Some ==> spec::valid(layout.segments@, layout.direct@, caps),
        !spec::valid(layout.segments@, layout.direct@, caps) ==> n is None,
{
    if !check(layout, caps) {
        return None;
    }
    let mut n: u64 = 1;
    let mut i: usize = 0;
    while i < layout.segments.len()
        invariant
            spec::valid(layout.segments@, layout.direct@, caps),
        decreases layout.segments.len() - i,
    {
        let s = &layout.segments[i];
        let m = tables(s.virt, s.phys, s.pages, caps.page_1g);
        if n > u64::MAX - m {
            return None;
        }
        n += m;
        i += 1;
    }
    let mut k: usize = 0;
    while k < layout.direct.len()
        invariant
            spec::valid(layout.segments@, layout.direct@, caps),
        decreases layout.direct.len() - k,
    {
        let r = &layout.direct[k];
        let m = tables(DIRECT_BASE + r.phys, r.phys, r.pages, caps.page_1g);
        if n > u64::MAX - m {
            return None;
        }
        n += m;
        k += 1;
    }
    Some(n)
}

} // verus!
