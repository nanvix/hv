// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The guest-memory benchmark (`perf-hardening`): `hv-testvmm --bench-map <MiB>` times MAP_GPA
//! and UNMAP_GPA of that much memory, in TSC cycles, with no payload. It runs once with memory that
//! the kernel is asked to back with huge pages, which hvdrv maps as large pages wherever it gets
//! them, and once with 4 KiB pages. A partition's first map may need deposits for the tables that
//! hv maps it with; its unmap returns them to hv's pool, where the later rounds find them.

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
        for page in bytes.chunks_mut(PAGE) {
            page[0] = 1;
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
