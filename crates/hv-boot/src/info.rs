// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Validating the BootInfo record that hvloader hands over (docs/architecture/boot.md). The
//! loader is trusted, but validation still guards against its bugs and against inconsistent
//! firmware data, and it turns the record into the facts that later proofs start from.

use vstd::prelude::*;

use hv_abi_verus::boot::{
    BOOT_INFO_MAGIC, BOOT_INFO_VERSION, BootInfo, Framebuffer, PAGE_SIZE, PERSISTENT_LOG_PAGES,
    PhysRange, pixel_format,
};

#[cfg(verus_only)]
use crate::map::spec::{count, shaped};
use crate::map::{self, Kind};

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// `size_of::<BootInfo>()`.
pub const BOOT_INFO_SIZE: u32 = 312;

/// Where low memory ends: an AP starts in real mode, so its trampoline lies below 1 MiB.
pub const LOW_MEMORY_END: u64 = 0x10_0000;

/// The least that the entry identity map covers: 4 GiB.
pub const IDENTITY_MIN: u64 = 0x1_0000_0000;

/// The end of the lower half of 4-level paging's address space, the most that the entry identity
/// map can cover: higher addresses aren't canonical.
pub const LOWER_HALF_END: u64 = 1 << 47;

/// What the entry identity map's end is a multiple of: the size of its smaller pages, 2 MiB.
pub const LARGE_PAGE: u64 = 0x20_0000;

/// The frames that 52-bit physical addresses reach, the most that x86-64 has.
pub const MAX_FRAMES: u64 = 1 << 40;

/// The frames `start..end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frames {
    pub start: u64,
    pub end: u64,
}

/// The ranges that BootInfo locates, and the record itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Range {
    Image,
    Pool,
    Trampoline,
    PersistentLog,
    PageTables,
    Stack,
    BootInfo,
    MemoryMap,
    Kernel,
    Initrd,
    Cmdline,
}

/// Where hv's memory, the memory that hvloader hands over with it, and the root's payloads lie,
/// as frames.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// hv's image.
    pub image: Frames,
    /// hv's boot-time pool.
    pub pool: Frames,
    /// The AP startup trampoline.
    pub trampoline: Frames,
    /// The persistent log region; empty if hvloader couldn't claim it.
    pub persistent_log: Frames,
    /// The entry page tables, which hv uses until it runs on its own.
    pub page_tables: Frames,
    /// The stack that hvloader enters hv on.
    pub stack: Frames,
    /// The BootInfo record.
    pub boot_info: Frames,
    /// The memory map, whose start needn't be page-aligned.
    pub memory_map: Frames,
    /// The root's kernel.
    pub kernel: Frames,
    /// The root's initramfs; empty if there's none.
    pub initrd: Frames,
    /// The root's command line, with its NUL.
    pub cmdline: Frames,
}

/// Why a BootInfo record is unusable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The magic, version, or size isn't this layout's.
    Header,
    /// The memory map isn't valid.
    Map(map::Error),
    /// A range doesn't start on a page, is empty although it's required, isn't whole pages
    /// although it's hv's, isn't the persistent log region's size, or ends above the
    /// physical-address limit.
    Range(Range),
    /// The AP trampoline doesn't lie below 1 MiB.
    Trampoline,
    /// hv's image isn't where hv is linked, or it's smaller than hv's link layout.
    Image,
    /// The command line doesn't end in a NUL.
    Cmdline,
    /// Two ranges overlap.
    Overlap(Range, Range),
    /// No single RAM descriptor holds the range.
    NotRam(Range),
    /// The framebuffer's geometry or pixel format is invalid, or it overlaps memory that may
    /// become the root's RAM.
    Framebuffer,
    /// The entry identity map doesn't cover 4 GiB, the memory that may become the root's RAM,
    /// and the framebuffer.
    Identity,
}

/// Validates `boot`, which hvloader handed over at the address `boot_info`, whose memory map is
/// `map`, and whose command line, with its NUL, is `cmdline`, for hv linked at `image_virt` and
/// spanning `image_size` bytes, on a platform whose physical addresses reach the frame `limit`.
/// Returns where hv's memory, the memory handed over with it, and the root's payloads lie.
pub fn validate(
    boot: &BootInfo,
    boot_info: u64,
    map: &[u8],
    cmdline: &[u8],
    limit: u64,
    image_virt: u64,
    image_size: u64,
) -> (result: Result<Layout, Error>)
    requires
        limit <= MAX_FRAMES,
    ensures
        result matches Ok(layout) ==> spec::valid(
            *boot,
            boot_info,
            map@,
            cmdline@,
            limit as nat,
            image_virt,
            image_size,
        ) && layout == spec::layout(*boot, boot_info),
{
    if boot.magic != BOOT_INFO_MAGIC || boot.version != BOOT_INFO_VERSION || boot.size
        != BOOT_INFO_SIZE {
        return Err(Error::Header);
    }
    let size = boot.memory_map.descriptor_size;
    if map.len() as u64 != boot.memory_map.size {
        return Err(Error::Map(map::Error::Format));
    }
    let descriptors = match map::check(map, size, boot.memory_map.descriptor_version, limit) {
        Ok(n) => n,
        Err(error) => return Err(Error::Map(error)),
    };
    let image = hv_frames(boot.hv.image, limit, Range::Image)?;
    let pool = hv_frames(boot.hv.pool, limit, Range::Pool)?;
    let trampoline = hv_frames(boot.hv.ap_trampoline, limit, Range::Trampoline)?;
    let persistent_log = log_frames(boot.hv.persistent_log, limit)?;
    let page_tables = hv_frames(boot.entry.page_tables, limit, Range::PageTables)?;
    let stack = hv_frames(boot.entry.stack, limit, Range::Stack)?;
    let record = covering(boot_info, BOOT_INFO_SIZE as u64, limit, Range::BootInfo)?;
    let memory_map = covering(boot.memory_map.base, boot.memory_map.size, limit, Range::MemoryMap)?;
    let root = boot.root;
    if root.kernel.size == 0 {
        return Err(Error::Range(Range::Kernel));
    }
    let kernel = placed(root.kernel.base, root.kernel.size, limit, Range::Kernel)?;
    let initrd = if root.initrd.size == 0 {
        let start = root.initrd.base / PAGE_SIZE;
        Frames { start, end: start }
    } else {
        placed(root.initrd.base, root.initrd.size, limit, Range::Initrd)?
    };
    let cmdline_len = match root.cmdline.size.checked_add(1) {
        Some(len) => len,
        None => return Err(Error::Range(Range::Cmdline)),
    };
    let cmdline_frames = placed(root.cmdline.base, cmdline_len, limit, Range::Cmdline)?;
    let trampoline_range = boot.hv.ap_trampoline;
    if trampoline_range.size > LOW_MEMORY_END || trampoline_range.base > LOW_MEMORY_END
        - trampoline_range.size {
        return Err(Error::Trampoline);
    }
    if boot.entry.image_virt != image_virt || boot.hv.image.size < image_size {
        return Err(Error::Image);
    }
    if cmdline.len() as u64 != cmdline_len || cmdline[cmdline.len() - 1] != 0 {
        return Err(Error::Cmdline);
    }
    let layout = Layout {
        image,
        pool,
        trampoline,
        persistent_log,
        page_tables,
        stack,
        boot_info: record,
        memory_map,
        kernel,
        initrd,
        cmdline: cmdline_frames,
    };
    check_ranges(&layout, map, size, descriptors)?;
    if !framebuffer(&boot.framebuffer, map, size, descriptors) {
        return Err(Error::Framebuffer);
    }
    if !identity(boot, map, size, descriptors) {
        return Err(Error::Identity);
    }
    proof {
        assert(spec::valid(*boot, boot_info, map@, cmdline@, limit as nat, image_virt, image_size))
            by {
            reveal(spec::apart_in_ram);
        }
    }
    Ok(layout)
}

/// Checks that no two of `layout`'s ranges share a frame, and that one RAM descriptor of the map,
/// which has `n` descriptors, holds each nonempty one. Fails at the first range, in `Range`'s
/// order, that overlaps a later one or that no RAM descriptor holds.
fn check_ranges(layout: &Layout, map: &[u8], size: u32, n: usize) -> (result: Result<(), Error>)
    requires
        shaped(map@, size as nat),
        n == count(map@, size as nat),
    ensures
        result is Ok ==> spec::apart_in_ram(layout.ranges(), map@, size as nat),
{
    let ranges = [
        layout.image,
        layout.pool,
        layout.trampoline,
        layout.persistent_log,
        layout.page_tables,
        layout.stack,
        layout.boot_info,
        layout.memory_map,
        layout.kernel,
        layout.initrd,
        layout.cmdline,
    ];
    let names = [
        Range::Image,
        Range::Pool,
        Range::Trampoline,
        Range::PersistentLog,
        Range::PageTables,
        Range::Stack,
        Range::BootInfo,
        Range::MemoryMap,
        Range::Kernel,
        Range::Initrd,
        Range::Cmdline,
    ];
    proof {
        assert(ranges@ =~= layout.ranges());
    }
    let mut i: usize = 0;
    while i < 11
        invariant
            ranges@ == layout.ranges(),
            i <= 11,
            shaped(map@, size as nat),
            n == count(map@, size as nat),
            forall|p: int, q: int|
                #![trigger ranges@[p], ranges@[q]]
                0 <= p < q < 11 && p < i ==> ranges@[p].disjoint(ranges@[q]),
            forall|p: int|
                0 <= p < i && !(#[trigger] ranges@[p]).is_empty() ==> spec::in_ram(
                    map@,
                    size as nat,
                    ranges@[p],
                ),
        decreases 11 - i,
    {
        let mut j = i + 1;
        while j < 11
            invariant
                ranges@ == layout.ranges(),
                i < j <= 11,
                forall|p: int, q: int|
                    #![trigger ranges@[p], ranges@[q]]
                    0 <= p < q < 11 && p < i ==> ranges@[p].disjoint(ranges@[q]),
                forall|q: int| i < q < j ==> ranges@[i as int].disjoint(#[trigger] ranges@[q]),
            decreases 11 - j,
        {
            if !disjoint(ranges[i], ranges[j]) {
                return Err(Error::Overlap(names[i], names[j]));
            }
            j += 1;
        }
        proof {
            assert forall|p: int, q: int| 0 <= p < q < 11 && p < i + 1 implies ranges@[p].disjoint(
                ranges@[q],
            ) by {
                if p == i {
                    assert(ranges@[i as int].disjoint(ranges@[q]));
                }
            }
        }
        if ranges[i].start < ranges[i].end && !in_ram(map, size, n, ranges[i]) {
            return Err(Error::NotRam(names[i]));
        }
        i += 1;
    }
    proof {
        reveal(spec::apart_in_ram);
    }
    Ok(())
}

/// The frames of `range`, one of hv's: it must be nonempty, whole pages, and placed below the
/// frame `limit`.
fn hv_frames(range: PhysRange, limit: u64, which: Range) -> (result: Result<Frames, Error>)
    requires
        limit <= MAX_FRAMES,
    ensures
        result matches Ok(frames) ==> spec::hv_range(range, limit as nat) && frames == spec::frames(
            range.base,
            range.size as nat,
        ),
{
    if range.size == 0 || !range.size.is_multiple_of(PAGE_SIZE) {
        return Err(Error::Range(which));
    }
    placed(range.base, range.size, limit, which)
}

/// The frames of the persistent log region `range`: none if it's empty, else it must be
/// exactly [`PERSISTENT_LOG_PAGES`] pages, placed below the frame `limit`.
fn log_frames(range: PhysRange, limit: u64) -> (result: Result<Frames, Error>)
    requires
        limit <= MAX_FRAMES,
    ensures
        result matches Ok(frames) ==> spec::log_range(range, limit as nat) && frames
            == spec::frames(range.base, range.size as nat),
{
    if range.size == 0 {
        let start = range.base / PAGE_SIZE;
        return Ok(Frames { start, end: start });
    }
    if range.size != PERSISTENT_LOG_PAGES * PAGE_SIZE {
        return Err(Error::Range(Range::PersistentLog));
    }
    hv_frames(range, limit, Range::PersistentLog)
}

/// The frames that hold the `len` bytes at `base`, which must start on a page and end at or
/// below the frame `limit`.
fn placed(base: u64, len: u64, limit: u64, which: Range) -> (result: Result<Frames, Error>)
    requires
        limit <= MAX_FRAMES,
    ensures
        result matches Ok(frames) ==> spec::placed(base, len as nat, limit as nat) && frames
            == spec::frames(base, len as nat),
{
    let start = base / PAGE_SIZE;
    let pages = len / PAGE_SIZE + if len.is_multiple_of(PAGE_SIZE) {
        0
    } else {
        1
    };
    if !base.is_multiple_of(PAGE_SIZE) || start > limit || pages > limit - start {
        return Err(Error::Range(which));
    }
    Ok(Frames { start, end: start + pages })
}

/// The frames that hold any of the `len` bytes at `base`, which needn't start on a page but must
/// end at or below the frame `limit`: none if `len` is 0.
fn covering(base: u64, len: u64, limit: u64, which: Range) -> (result: Result<Frames, Error>)
    requires
        limit <= MAX_FRAMES,
    ensures
        result matches Ok(frames) ==> spec::within(base, len as nat, limit as nat) && frames
            == spec::covering(base, len as nat),
{
    let end = match base.checked_add(len) {
        Some(end) => end,
        None => return Err(Error::Range(which)),
    };
    let last = end / PAGE_SIZE + if end.is_multiple_of(PAGE_SIZE) {
        0
    } else {
        1
    };
    if last > limit {
        return Err(Error::Range(which));
    }
    let start = base / PAGE_SIZE;
    Ok(
        Frames {
            start,
            end: if len == 0 {
                start
            } else {
                last
            },
        },
    )
}

/// Whether `a` and `b` share no frame.
fn disjoint(a: Frames, b: Frames) -> (r: bool)
    ensures
        r == a.disjoint(b),
{
    a.end <= a.start || b.end <= b.start || a.end <= b.start || b.end <= a.start
}

/// Whether one RAM descriptor of the map, which has `n` descriptors, holds every frame of
/// `frames`.
fn in_ram(map: &[u8], size: u32, n: usize, frames: Frames) -> (found: bool)
    requires
        shaped(map@, size as nat),
        n == count(map@, size as nat),
    ensures
        found ==> spec::in_ram(map@, size as nat, frames),
{
    let mut i = 0;
    while i < n
        invariant
            shaped(map@, size as nat),
            n == count(map@, size as nat),
        decreases n - i,
    {
        let d = map::descriptor(map, size, i);
        let first = d.physical_start / PAGE_SIZE;
        if matches!(map::kind(d.memory_type, d.attribute), Kind::Ram) && first <= frames.start
            && first <= frames.end && frames.end - first <= d.pages {
            proof {
                assert(spec::holds(
                    crate::map::spec::descriptor(map@, size as nat, i as int),
                    frames,
                ));
            }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether `fb` is absent, or a valid mode of 32-bit pixels outside the memory that may become the
/// root's RAM, in a map of `n` descriptors.
fn framebuffer(fb: &Framebuffer, map: &[u8], size: u32, n: usize) -> (ok: bool)
    requires
        shaped(map@, size as nat),
        n == count(map@, size as nat),
    ensures
        ok ==> spec::framebuffer(*fb, map@, size as nat),
{
    if fb.memory.size == 0 {
        return true;
    }
    let pixels = match (fb.stride as u64).checked_mul(fb.height as u64) {
        Some(pixels) => pixels,
        None => return false,
    };
    if fb.width == 0 || fb.height == 0 || fb.stride < fb.width || pixels > fb.memory.size / 4 {
        return false;
    }
    let end = match fb.memory.base.checked_add(fb.memory.size) {
        Some(end) => end,
        None => return false,
    };
    let format = fb.format.0;
    let known = format == pixel_format::RGB.0 || format == pixel_format::BGR.0 || (format
        == pixel_format::BITMASK.0 && masks(fb));
    if !known {
        return false;
    }
    let frames = Frames {
        start: fb.memory.base / PAGE_SIZE,
        end: end / PAGE_SIZE + if end.is_multiple_of(PAGE_SIZE) {
            0
        } else {
            1
        },
    };
    let mut i = 0;
    while i < n
        invariant
            shaped(map@, size as nat),
            n == count(map@, size as nat),
            frames == spec::framebuffer_frames(*fb),
            forall|j: int|
                0 <= j < i && crate::map::spec::may_be_ram(
                    (#[trigger] crate::map::spec::descriptor(map@, size as nat, j)).kind(),
                ) ==> frames.is_empty() || crate::map::spec::descriptor(map@, size as nat, j).end()
                    <= frames.start || frames.end <= crate::map::spec::descriptor(
                    map@,
                    size as nat,
                    j,
                ).first(),
        decreases n - i,
    {
        let d = map::descriptor(map, size, i);
        let first = d.physical_start / PAGE_SIZE;
        if map::may_be_ram(map::kind(d.memory_type, d.attribute)) && frames.start < frames.end
            && first < frames.end && (frames.start < first || frames.start - first < d.pages) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether the color masks of `fb` are runs of bits that don't overlap each other or the
/// reserved mask.
fn masks(fb: &Framebuffer) -> (ok: bool)
    ensures
        ok == spec::masks(*fb),
{
    let (red, green, blue) = (fb.red_mask, fb.green_mask, fb.blue_mask);
    contiguous(red) && contiguous(green) && contiguous(blue) && red & green == 0 && red & blue == 0
        && green & blue == 0 && (red | green | blue) & fb.reserved_mask == 0
}

/// Whether `mask` is one run of set bits.
fn contiguous(mask: u32) -> (r: bool)
    ensures
        r == spec::contiguous(mask),
{
    mask != 0 && (mask | mask.wrapping_sub(1)).wrapping_add(1) & mask == 0
}

/// Whether the entry identity map is 2 MiB-aligned, stays in the lower half, and covers 4 GiB,
/// every descriptor of the map's `n` whose memory may become the root's RAM, and the framebuffer.
fn identity(boot: &BootInfo, map: &[u8], size: u32, n: usize) -> (ok: bool)
    requires
        shaped(map@, size as nat),
        n == count(map@, size as nat),
    ensures
        ok ==> spec::identity(*boot, map@, size as nat),
{
    let end = boot.entry.identity_end;
    if !end.is_multiple_of(LARGE_PAGE) || end < IDENTITY_MIN {
        return false;
    }
    if end > LOWER_HALF_END {
        return false;
    }
    let fb = boot.framebuffer.memory;
    if fb.size != 0 && (fb.base > end || fb.size > end - fb.base) {
        return false;
    }
    let mut i = 0;
    while i < n
        invariant
            shaped(map@, size as nat),
            n == count(map@, size as nat),
            end == boot.entry.identity_end,
            end as nat % LARGE_PAGE as nat == 0,
            forall|j: int|
                0 <= j < i && crate::map::spec::may_be_ram(
                    (#[trigger] crate::map::spec::descriptor(map@, size as nat, j)).kind(),
                ) ==> crate::map::spec::descriptor(map@, size as nat, j).end() * PAGE_SIZE as nat
                    <= end as nat,
        decreases n - i,
    {
        let d = map::descriptor(map, size, i);
        let first = d.physical_start / PAGE_SIZE;
        let last = end / PAGE_SIZE;
        if map::may_be_ram(map::kind(d.memory_type, d.attribute)) && (first > last || d.pages > last
            - first) {
            return false;
        }
        i += 1;
    }
    true
}

} // verus!

const _: () = assert!(size_of::<BootInfo>() == BOOT_INFO_SIZE as usize);
