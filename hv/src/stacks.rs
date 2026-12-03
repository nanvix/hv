// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The CPUs' stacks (docs/architecture/memory.md): each CPU's own stack, which an AP starts on,
//! and its IST stacks, for the exceptions that may arrive on a broken stack. Their frames come
//! from the boot pool, and hv's page tables map them in a region of their own below hv's image,
//! each above a page that they leave unmapped, so an overflow faults instead of running into the
//! memory below.
//!
//! The bootstrap processor runs on the boot stack, and uses static IST stacks until hv's page
//! tables map its own.

use alloc::vec::Vec;

use hv_abi::boot::PAGE_SIZE;
use hv_paging::hv::{Access, Cache, Segment};

use crate::memory;
use crate::percpu::MAX_CPUS;

/// Where the region starts: below hv's image, at `0xffffffff80000000`, and above the direct map.
const REGION: u64 = 0xffff_ffff_7000_0000;

/// The pages of a CPU's slot in the region.
const SLOT_PAGES: u64 = 64;

/// A CPU's stacks, its own and then IST1 to IST3, as the first page of each in the CPU's slot and
/// its pages. A guard page lies below each of them, and above the last one. A CPU's own stack is
/// 128 KiB: in a dev build, an AP that ran the root's vCPU loop through INIT-SIPI cycles has used
/// 48 KiB of it.
const STACKS: [(u64, u64); 4] = [(1, 32), (34, 4), (39, 4), (44, 4)];

/// The frames of a CPU's stacks.
const FRAMES: u64 = 32 + 4 + 4 + 4;

/// The size of an IST stack.
const IST_SIZE: usize = 4 * PAGE_SIZE as usize;

const _: () = assert!(REGION + MAX_CPUS as u64 * SLOT_PAGES * PAGE_SIZE <= 0xffff_ffff_8000_0000);
// The guard page above the last stack lies in the slot, and the frames cover every stack.
const _: () = assert!(
    STACKS[3].0 + STACKS[3].1 < SLOT_PAGES
        && FRAMES == STACKS[0].1 + STACKS[1].1 + STACKS[2].1 + STACKS[3].1
);

/// The IST stacks that the bootstrap processor uses until hv's page tables map its own.
static mut BOOT_IST: [[u8; IST_SIZE]; 3] = [[0; IST_SIZE]; 3];

/// Takes the stacks of the first `cpus` CPUs, at most [`MAX_CPUS`], from the boot pool, and
/// returns the segments that map them, for hv's page tables: read-write, write-back, and global.
/// Returns `None` if the pool can't spare them.
pub fn segments(cpus: usize) -> Option<Vec<Segment>> {
    let cpus = cpus.min(MAX_CPUS) as u64;
    let mut phys = memory::alloc_frames(FRAMES * cpus)?;
    let mut segments = Vec::new();
    for cpu in 0..cpus {
        for (page, pages) in STACKS {
            segments.push(Segment {
                virt: slot(cpu) + page * PAGE_SIZE,
                phys,
                pages,
                access: Access::ReadWrite,
                cache: Cache::WriteBack,
                global: true,
            });
            phys += pages * PAGE_SIZE;
        }
    }
    Some(segments)
}

/// The top of the own stack of the CPU whose index is `index`.
pub fn top(index: u32) -> u64 {
    end(index, STACKS[0])
}

/// The tops of the IST stacks of the CPU whose index is `index`, IST1 first.
pub fn ist(index: u32) -> [u64; 3] {
    [STACKS[1], STACKS[2], STACKS[3]].map(|stack| end(index, stack))
}

/// The tops of the bootstrap processor's static IST stacks.
pub fn boot_ist() -> [u64; 3] {
    let stacks = &raw const BOOT_IST;
    // SAFETY: only the addresses are taken.
    [0, 1, 2].map(|i| unsafe { &raw const (*stacks)[i] } as u64 + IST_SIZE as u64)
}

/// The start of the slot of the CPU whose index is `index`.
fn slot(index: u64) -> u64 {
    REGION + index * SLOT_PAGES * PAGE_SIZE
}

/// The top of `stack`, a stack of the CPU whose index is `index`.
fn end(index: u32, (page, pages): (u64, u64)) -> u64 {
    slot(u64::from(index)) + (page + pages) * PAGE_SIZE
}
