// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's own page tables (docs/architecture/memory.md): its image at its link addresses, page by
//! page with each section's rights, the other memory that hv maps at fixed addresses, such as
//! stacks with guard pages between them, and a direct map of physical memory. Every mapping is
//! supervisor-only, and none is both writable and executable.

use vstd::prelude::*;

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

/// The value of IA32_PAT that the memory types of hv's mappings assume, the power-up default:
/// entry 0 is write-back and entry 3 uncacheable. hv writes it before it loads its tables.
pub const PAT: u64 = 0x0007_0406_0007_0406;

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
            decreases i - j,
        {
            let t = &layout.segments[j];
            if !apart(t.virt, t.pages, s.virt, s.pages) {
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
            forall|c: int| 0 <= c < k ==> spec::range_ok(#[trigger] ranges[c], max),
            forall|c: int| 0 < c < k ==> spec::sorted(ranges[c - 1], #[trigger] ranges[c]),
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
        k += 1;
    }
    true
}

} // verus!
