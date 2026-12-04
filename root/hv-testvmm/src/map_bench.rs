// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The guest-memory benchmark (`perf-hardening`): `hv-testvmm --bench-map <MiB>` times MAP_GPA
//! and UNMAP_GPA of that much memory, in TSC cycles, with no payload. It runs once with memory that
//! the kernel is asked to back with huge pages, which hvdrv maps as large pages wherever it gets
//! them, and once with 4 KiB pages, none of which hvdrv can map as a large page. A partition's
//! first map may need deposits for the tables that hv maps it with; its unmap returns them to hv's
//! pool, where the later rounds find them.

use std::io::Write;

use anyhow::{Result, ensure};
use libhv::{Hv, MapFlags};

use crate::bench::{report, tsc};
use crate::{LARGE_PAGE, Memory};

/// The maps of each kind, each followed by its unmap.
pub const MAP_ROUNDS: usize = 16;
/// The most memory that `--bench-map` maps, in MiB.
const MAX_MIB: u64 = 4096;
/// The page size that the memory is touched by.
const PAGE: usize = 4096;
/// The 4 KiB pages in a large page.
const LARGE_PAGES: usize = LARGE_PAGE / PAGE;

/// Times MAP_GPA and UNMAP_GPA of `mib` MiB at guest address 0, [`MAP_ROUNDS`] times each with
/// huge pages and with 4 KiB pages, in a partition of their own, and writes the lines
/// `map-<kind>-first`, `map-<kind>`, and `unmap-<kind>` for `large` and `small`, and the size.
pub fn bench_map(hv: &Hv, mib: u64, out: &mut impl Write) -> Result<()> {
    ensure!(
        (2..=MAX_MIB).contains(&mib) && mib.is_multiple_of(2),
        "the memory to map must be an even number of MiB, from 2 to {MAX_MIB}"
    );
    let size = usize::try_from(mib << 20)?;
    writeln!(out, "perf: map-size mib={mib}")?;
    for (kind, huge) in [("large", true), ("small", false)] {
        let mut memory = Memory::new(size, LARGE_PAGE)?;
        let bytes = memory.as_mut_slice();
        advise(bytes, huge)?;
        // The pages fault in now, so that the maps time hvdrv's pins and hv's calls alone.
        for page in fault_order(bytes.len() / PAGE) {
            bytes[page * PAGE] = 1;
        }
        if !huge {
            check_small(bytes)?;
        }
        let partition = hv.create_partition()?;
        let flags = MapFlags {
            writable: true,
            executable: false,
        };
        let (mut maps, mut unmaps) = (Vec::new(), Vec::new());
        for _ in 0..MAP_ROUNDS {
            let start = tsc();
            // SAFETY: The memory outlives the mapping, which the round unmaps, or the partition's
            // teardown if it fails, and nothing references it meanwhile.
            unsafe { partition.map_gpa_range(memory.ptr.as_ptr(), size, 0, flags) }?;
            let mapped = tsc();
            partition.unmap_gpa_range(0, size as u64)?;
            let unmapped = tsc();
            maps.push(mapped.wrapping_sub(start));
            unmaps.push(unmapped.wrapping_sub(mapped));
        }
        report(out, &format!("map-{kind}-first"), &mut maps[..1])?;
        report(out, &format!("map-{kind}"), &mut maps[1..])?;
        report(out, &format!("unmap-{kind}"), &mut unmaps)?;
    }
    Ok(())
}

/// Asks the kernel to back `bytes` with huge pages if `huge`, and with 4 KiB pages otherwise. The
/// allocator's zeroing has faulted the pages in already, with whatever backing the kernel picked,
/// and advice doesn't change the backing of present pages: so they go first (`MADV_DONTNEED`,
/// which leaves private anonymous memory reading as zeros), and fault in again as advised.
#[cfg(target_os = "linux")]
fn advise(bytes: &mut [u8], huge: bool) -> Result<()> {
    let backing = if huge {
        libc::MADV_HUGEPAGE
    } else {
        libc::MADV_NOHUGEPAGE
    };
    for advice in [libc::MADV_DONTNEED, backing] {
        // SAFETY: The range is the memory's, which nothing else references, and is private and
        // anonymous: the advice drops its zeroed pages or changes how it's backed, not what it
        // reads.
        let result = unsafe { libc::madvise(bytes.as_mut_ptr().cast(), bytes.len(), advice) };
        ensure!(result == 0, "madvise: {}", std::io::Error::last_os_error());
    }
    Ok(())
}

/// Elsewhere, only tests run, against libhv's fake device, and the backing doesn't matter.
#[cfg(not(target_os = "linux"))]
fn advise(_bytes: &mut [u8], _huge: bool) -> Result<()> {
    Ok(())
}

/// The order that `pages` pages fault in: the even ones, then the odd ones. Pages that fault in one
/// after another often get neighbouring frames, since the kernel's allocator hands frames out in
/// order, and hvdrv maps 512 pages as a large page wherever their frames are contiguous from a
/// 2 MiB-aligned one. In this order, neighbouring pages fault in about `pages / 2` apart, so frames
/// that come in order, upward or downward, are never neighbours there.
fn fault_order(pages: usize) -> impl Iterator<Item = usize> {
    (0..pages).step_by(2).chain((1..pages).step_by(2))
}

/// Fails if hvdrv could map any 2 MiB of `bytes`, which are 2 MiB-aligned and mapped at guest
/// address 0, as a large page: [`fault_order`] makes it unlikely, but doesn't rule it out.
fn check_small(bytes: &[u8]) -> Result<()> {
    let (chunks, _) = bytes.as_chunks::<LARGE_PAGE>();
    for (index, chunk) in chunks.iter().enumerate() {
        ensure!(
            !large(&frames(chunk)?),
            "the 4 KiB pages at guest address {:#x} have contiguous frames from a 2 MiB-aligned \
             one, which hvdrv maps as a large page: run --bench-map again",
            index * LARGE_PAGE
        );
    }
    Ok(())
}

/// Whether hvdrv maps the 4 KiB pages with `frames`, from a 2 MiB-aligned guest address, as a large
/// page: whether the frames are contiguous from a 2 MiB-aligned one.
fn large(frames: &[u64]) -> bool {
    frames.len() == LARGE_PAGES
        && frames[0].is_multiple_of(LARGE_PAGES as u64)
        && frames
            .iter()
            .zip(frames[0]..)
            .all(|(&frame, next)| frame == next)
}

/// The frames of `chunk`'s pages, from `/proc/self/pagemap`. It shows them only to root, which
/// hv-testvmm is, since only root opens `/dev/hv`: to anyone else, they read as zeros, which make
/// no large page.
#[cfg(target_os = "linux")]
fn frames(chunk: &[u8]) -> Result<Vec<u64>> {
    use std::fs::File;
    use std::os::unix::fs::FileExt;

    use anyhow::Context;

    // A pagemap entry's bit that says its page is present, and the bits of the page's frame.
    const PRESENT: u64 = 1 << 63;
    const FRAME: u64 = (1 << 55) - 1;
    let pagemap = File::open("/proc/self/pagemap").context("failed to open /proc/self/pagemap")?;
    let mut entries = vec![0; chunk.len() / PAGE * 8];
    let offset = chunk.as_ptr() as usize / PAGE * 8;
    pagemap
        .read_exact_at(&mut entries, offset as u64)
        .context("failed to read /proc/self/pagemap")?;
    let (words, _) = entries.as_chunks::<8>();
    let frame = |word: &[u8; 8]| {
        let entry = u64::from_le_bytes(*word);
        if entry & PRESENT != 0 {
            entry & FRAME
        } else {
            0
        }
    };
    Ok(words.iter().map(frame).collect())
}

/// Elsewhere, only tests run, against libhv's fake device, and no frames show.
#[cfg(not(target_os = "linux"))]
fn frames(chunk: &[u8]) -> Result<Vec<u64>> {
    Ok(vec![0; chunk.len() / PAGE])
}

#[cfg(test)]
mod tests;
