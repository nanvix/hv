// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::tlfs;

use super::*;
use crate::partition::tests::Table;
use crate::ports::Rights;

/// The hypercall MSR's value that enables the page at guest frame `gfn`.
const fn enabled(gfn: u64) -> u64 {
    (gfn << PAGE_SHIFT) | ENABLE
}

/// A table with a child, 1, that maps guest frame 0x10 to root frame 0x20 with write access, and
/// 0x11 to 0x21 without.
fn table() -> Table {
    let mut t = crate::partition::tests::table(4, 8);
    assert_eq!(t.create_partition(Ghost::assume_new()).0, Ok(1));
    for (gfn, frame, write) in [(0x10, 0x20, true), (0x11, 0x21, false)] {
        let rights = Rights {
            read: true,
            write,
            execute: true,
        };
        let mapped = t
            .map_gpa(1, gfn, frame, rights, false, Ghost::assume_new())
            .0;
        assert_eq!(mapped, Ok(()));
    }
    t
}

/// What root frame `frame` holds, as hv wrote it, if it did.
fn written(t: &Table, frame: u64) -> Option<[u8; 4096]> {
    t.vps.root.borrow().get(&frame).copied()
}

#[test]
fn enabling_the_page_writes_its_code_into_the_frame_that_the_child_maps_writable() {
    let t = table();
    assert!(t.write_page(1, 0, enabled(0x10), Ghost::assume_new()));
    let page = written(&t, 0x20).unwrap();
    let code = tlfs::hypercall_code(tlfs::VMCALL);
    assert_eq!(page[..code.len()], code);
    assert!(page[code.len()..].iter().all(|&byte| byte == tlfs::INT3));
}

#[test]
fn a_page_that_the_child_maps_read_only_or_not_at_all_takes_nothing() {
    let t = table();
    assert!(!t.write_page(1, 0, enabled(0x11), Ghost::assume_new()));
    assert!(!t.write_page(1, enabled(0x10), enabled(0x12), Ghost::assume_new()));
    assert!(t.vps.root.borrow().is_empty());
}

#[test]
fn a_page_that_stays_where_it_is_or_is_disabled_needs_no_write() {
    let t = table();
    // The page stays enabled where it is, the lock bit aside, or it's disabled, wherever the MSR
    // names: on an unmapped guest frame too.
    assert!(t.write_page(1, enabled(0x11), enabled(0x11) | 2, Ghost::assume_new()));
    assert!(t.write_page(1, enabled(0x10), 0x12 << PAGE_SHIFT, Ghost::assume_new()));
    assert!(t.vps.root.borrow().is_empty());
    // A disabled page that the MSR enables again where it was is written again.
    assert!(t.write_page(1, 0x10 << PAGE_SHIFT, enabled(0x10), Ghost::assume_new()));
    assert!(written(&t, 0x20).is_some());
}
