// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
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
