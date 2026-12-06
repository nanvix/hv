// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::amdvi::io_table::{AmdIo, IR, IW};
use crate::mem::VtdMem;
use crate::regs::sim::{HostFrames, host_clflush};
use hv_paging::table::Leaf;

/// An empty domain in host pages, with at most `tables` of them, and pages of up to `max_leaf`
/// levels.
fn domain(tables: usize, max_leaf: u64) -> Domain<SecondStage, VtdMem, HostFrames> {
    // SAFETY: the allocator's frames are host pages, at offset 0, that only the tables use, and
    // the memory flushes only where CPUID reports `clflush`.
    let mem = unsafe { VtdMem::new(0, host_clflush()) };
    Domain::new(mem, HostFrames::new(tables), max_leaf, 1 << 48).unwrap()
}

/// The page that maps frame `f`.
fn page(d: &Domain<SecondStage, VtdMem, HostFrames>, f: u64) -> Option<Leaf<Rights>> {
    d.table.lookup(f << 12)
}

#[test]
fn maps_frames_to_themselves_with_the_largest_pages() {
    let mut d = domain(16, 3);
    // 4 KiB pages up to 2 MiB, 2 MiB pages up to 1 GiB, one 1 GiB page, and a 4 KiB page.
    assert_eq!(d.map(0x100, 0x80001), Ok(()));
    let rw = Rights {
        read: true,
        write: true,
    };
    let leaf = |addr, level| {
        Some(Leaf {
            addr,
            level,
            attrs: rw,
        })
    };
    assert_eq!(page(&d, 0xff), None);
    assert_eq!(page(&d, 0x100), leaf(0x10_0000, 1));
    assert_eq!(page(&d, 0x1ff), leaf(0x1f_f000, 1));
    assert_eq!(page(&d, 0x234), leaf(0x20_0000, 2));
    assert_eq!(page(&d, 0x3_ffff), leaf(0x3fe0_0000, 2));
    assert_eq!(page(&d, 0x4_0000), leaf(0x4000_0000, 3));
    assert_eq!(page(&d, 0x7_ffff), leaf(0x4000_0000, 3));
    assert_eq!(page(&d, 0x8_0100), leaf(0x8010_0000, 1));
    assert_eq!(page(&d, 0x8_0101), None);
}

#[test]
fn keeps_to_small_pages_where_units_lack_large_ones() {
    let mut d = domain(4, 1);
    assert_eq!(d.map(0x200, 0x200), Ok(()));
    assert_eq!(
        page(&d, 0x300),
        Some(Leaf {
            addr: 0x30_0000,
            level: 1,
            attrs: Rights {
                read: true,
                write: true
            }
        })
    );
}

#[test]
fn runs_out_of_tables() {
    // The root and the tables of the first 2 MiB fit, but not those of the 2 MiB at 1 GiB.
    let mut d = domain(4, 1);
    assert_eq!(d.map(0, 0x200), Ok(()));
    assert_eq!(d.map(0x4_0000, 0x200), Err(OutOfMemory));
}

fn rw_leaf(addr: u64, level: u64) -> Option<Leaf<Rights>> {
    Some(Leaf {
        addr,
        level,
        attrs: Rights {
            read: true,
            write: true,
        },
    })
}

#[test]
fn hides_and_reveals_a_frame_of_a_large_page() {
    let mut d = domain(16, 3);
    assert_eq!(d.map(0, 0x8_0000), Ok(()));
    assert_eq!(page(&d, 0x4_1234), rw_leaf(0x4000_0000, 3));
    assert_eq!(d.hide(0x4_1234), Ok(()));
    assert_eq!(page(&d, 0x4_1234), None);
    // The 1 GiB page became 2 MiB pages, and the frame's 2 MiB page 4 KiB pages.
    assert_eq!(page(&d, 0x4_1233), rw_leaf(0x4123_3000, 1));
    assert_eq!(page(&d, 0x4_1400), rw_leaf(0x4140_0000, 2));
    assert_eq!(page(&d, 0x7_ffff), rw_leaf(0x7fe0_0000, 2));
    assert_eq!(page(&d, 0x1_0000), rw_leaf(0, 3));
    d.reveal(0x4_1234);
    assert_eq!(page(&d, 0x4_1234), rw_leaf(0x4123_4000, 1));
}

#[test]
fn hides_nothing_when_it_runs_out_of_tables() {
    // The root and a page-directory-pointer table map 1 GiB pages; one more table splits one.
    let mut d = domain(3, 3);
    assert_eq!(d.map(0, 0x4_0000), Ok(()));
    assert_eq!(d.hide(0x123), Err(OutOfMemory));
    assert_eq!(page(&d, 0x123), rw_leaf(0, 2));
}

#[test]
fn takes_the_context_tables_from_its_allocator() {
    // SAFETY: the allocator's frames are host pages, at offset 0, that only the tables use, and
    // the memory flushes only where CPUID reports `clflush`.
    let mem = || unsafe { VtdMem::new(0, host_clflush()) };
    // The domain's root, then the context and root tables.
    let mut d = domain(3, 3);
    let tables = d.context_tables(mem(), u64::MAX).unwrap();
    assert_ne!(tables.root(), d.root());
    assert_eq!(
        domain(2, 3).context_tables(mem(), u64::MAX).err(),
        Some(OutOfMemory)
    );
}

#[test]
fn builds_amd_tables_whose_references_name_the_level_below() {
    // SAFETY: as in `domain`.
    let mem = unsafe { VtdMem::new(0, host_clflush()) };
    let mut d: Domain<AmdIo, VtdMem, HostFrames> =
        Domain::new(mem, HostFrames::new(16), 3, 1 << 48).unwrap();
    assert_eq!(d.map(0, 0x8_0000), Ok(()));
    assert_eq!(d.hide(0x4_1234), Ok(()));
    // SAFETY: the tables are host pages, at offset 0, and `i` is below 512.
    let entry = |table: u64, i: u64| unsafe { ((table + 8 * i) as *const u64).read_volatile() };
    let addr = |entry: u64| entry & 0x000f_ffff_ffff_f000;
    let rights = IR | IW | 1;
    // The root's entry 0 references level 3, which maps the first GiB with a page (Next Level 0).
    let l4 = entry(d.root(), 0);
    assert_eq!(l4 & !0x000f_ffff_ffff_f000, (3 << 9) | rights);
    assert_eq!(entry(addr(l4), 0), rights);
    // Hiding split the second GiB down to the frame's 4 KiB pages, through Next Levels 2 and 1.
    let l3 = entry(addr(l4), 1);
    assert_eq!(l3 & !0x000f_ffff_ffff_f000, (2 << 9) | rights);
    let l2 = entry(addr(l3), 9);
    assert_eq!(l2 & !0x000f_ffff_ffff_f000, (1 << 9) | rights);
    assert_eq!(entry(addr(l2), 0x33), 0x4123_3000 | rights);
    assert_eq!(entry(addr(l2), 0x34), 0);
    d.reveal(0x4_1234);
    assert_eq!(entry(addr(l2), 0x34), 0x4123_4000 | rights);
}

/// A run that the allocator hands out for the device table stays out of the domain's tables:
/// they take the frames after it, and the run counts in use.
#[test]
fn takes_a_run_that_its_tables_never_use() {
    const BASE: u64 = 0x10_0000;
    let layout = std::alloc::Layout::from_size_align(6 * 0x1000, 0x1000).unwrap();
    // SAFETY: the layout has a nonzero size.
    let buffer = unsafe { std::alloc::alloc_zeroed(layout) } as u64;
    assert_ne!(buffer, 0);
    let bump = hv_paging::mem::Bump::new(BASE, 6).unwrap();
    // SAFETY: the allocator's 6 frames from `BASE` on are the buffer, at its offset, which only
    // the tables use.
    let mem = unsafe { VtdMem::new(buffer - BASE, false) };
    let mut d: Domain<AmdIo, VtdMem, _> = Domain::new(mem, bump, 3, 1 << 48).unwrap();
    assert_eq!(d.take_run(3), Ok(BASE + 0x1000));
    // The first 2 MiB take a table at each of levels 3 and 2, from the frames after the run.
    d.map(0, 0x200).unwrap();
    assert_eq!(d.take_run(1), Err(OutOfMemory));
    // SAFETY: `alloc_zeroed` allocated the buffer with `layout`, and nothing reads the tables
    // anymore.
    unsafe { std::alloc::dealloc(buffer as *mut u8, layout) };
}
