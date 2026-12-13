// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

extern crate std;
use std::alloc::{Layout, alloc_zeroed, dealloc};
use std::collections::{BTreeMap, BTreeSet};

use hv_guest::memo::{Memo, walk};
use hv_guest::regs::{Features, Regs};
use hv_guest::translate::Mapping;
use hv_guest::translation::Fault;
use hv_paging::mem::DirectRam;

use crate::doubles::ports::{Space, Words};
use crate::ports::Rights;

const READ: Rights = Rights {
    read: true,
    write: false,
    execute: false,
};

/// An address space that maps each guest frame of `pages` to its host frame, with its rights.
fn space(pages: &[(u64, u64, Rights)]) -> Space {
    Space {
        root: 0,
        translations: pages
            .iter()
            .map(|&(gfn, frame, rights)| (gfn, (frame, rights)))
            .collect(),
        tables: BTreeMap::new(),
        large: BTreeSet::new(),
    }
}

#[test]
fn words_are_read_where_the_space_maps_their_frame_readable() {
    let write_only = Rights {
        read: false,
        write: true,
        execute: false,
    };
    let space = space(&[(3, 0x40, READ), (4, 0x41, write_only), (6, 1 << 40, READ)]);
    let ram = Words([(0x40_018, 7), (0x40_ff8, 9), (0x41_000, 8)].into());
    let mem = SpaceMemory::new(&space, ram);
    assert_eq!(mem.read(0x3018), Some(7));
    assert_eq!(mem.read(0x3ff8), Some(9));
    assert_eq!(mem.read(0x3020), Some(0));
    // Without the read right, not mapped, and at a frame beyond 2^40.
    for gpa in [0x4000, 0x5000, 0x6000] {
        assert_eq!(mem.read(gpa), None);
    }
    assert!(mem.mapped(0x4000) && mem.mapped(0x6000) && !mem.mapped(0x5000));
}

#[test]
fn hvs_direct_ram_serves_reads_through_the_space() {
    let layout = Layout::from_size_align(0x1000, 0x1000).unwrap();
    // SAFETY: the layout has a nonzero size.
    let base = unsafe { alloc_zeroed(layout) } as u64;
    assert_ne!(base, 0);
    // SAFETY: word 2 is in the buffer.
    unsafe { (base as *mut u64).add(2).write(0x55) };
    let space = space(&[(3, 0x40, READ)]);
    // SAFETY: the only frame that the space maps, 0x40, is the buffer.
    let ram = unsafe { DirectRam::new(base.wrapping_sub(0x40_000)) };
    let mem = SpaceMemory::new(&space, ram);
    assert_eq!(mem.read(0x3010), Some(0x55));
    assert_eq!(mem.read(0x3018), Some(0));
    // SAFETY: `alloc_zeroed` allocated the buffer with this layout.
    unsafe { dealloc(base as *mut u8, layout) };
}

#[test]
fn the_walker_reads_a_childs_page_tables_through_its_space() {
    // 4-level paging from guest frame 1: the tables at guest frames 1 to 4, in host frames 0x11
    // to 0x14, map linear page 5 to guest frame 0x99.
    let words = Words(
        [
            (0x11_000, 0x2007),
            (0x12_000, 0x3007),
            (0x13_000, 0x4007),
            (0x14_028, 0x99_007),
        ]
        .into(),
    );
    let tables = [(1, 0x11, READ), (2, 0x12, READ), (3, 0x13, READ)];
    let features = Features {
        maxphyaddr: 39,
        page_1g: true,
        pse36: true,
        amd: false,
    };
    let regs = Regs {
        cr0: (1 << 31) | 1,
        cr3: 0x1000,
        cr4: 1 << 5,
        efer: (1 << 10) | (1 << 8),
        pdptes: [0; 4],
        pkru: 0,
        pkrs: 0,
    };

    // The page table's guest frame isn't mapped.
    let partial = space(&tables);
    let mem = SpaceMemory::new(&partial, Words(words.0.clone()));
    assert_eq!(
        walk(&mem, &mut Memo::new(), &features, &regs, 0x5123),
        Err(Fault::Unreadable(0x4028))
    );
    assert!(!mem.mapped(0x4028));

    let full = space(&[tables[0], tables[1], tables[2], (4, 0x14, READ)]);
    let mem = SpaceMemory::new(&full, words);
    let mut memo = Memo::new();
    assert!(matches!(
        walk(&mem, &mut memo, &features, &regs, 0x5123),
        Ok(Mapping::Paged(t)) if t.page == 0x99_000
    ));
    assert_eq!(
        walk(&mem, &mut memo, &features, &regs, 0x6000),
        Err(Fault::NotPresent)
    );
}
