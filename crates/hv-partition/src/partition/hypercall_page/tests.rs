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
    assert_eq!(t.create_partition(false, Ghost::assume_new()).0, Ok(1));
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

/// The hypercall page's MSRs of child 1, as the VP directory holds them.
fn page_msrs(t: &Table) -> (u64, u64) {
    t.vps.page_msrs[&1]
}

#[test]
fn a_guest_os_id_write_takes_any_value_and_keeps_the_hypercall_msr() {
    let mut t = table();
    assert!(
        t.write_page_msr(1, MSR_HYPERCALL, enabled(0x10), Ghost::assume_new())
            .0
    );
    t.vps.root.borrow_mut().clear();
    let id = 0x8100_0000_0000_0000;
    assert!(
        t.write_page_msr(1, MSR_GUEST_OS_ID, id, Ghost::assume_new())
            .0
    );
    assert_eq!(page_msrs(&t), (id, enabled(0x10)));
    assert!(t.vps.root.borrow().is_empty());
}

#[test]
fn a_hypercall_msr_write_sets_the_msr_and_writes_the_page_where_it_moves() {
    let mut t = table();
    let writes = t.vps.word_writes.len();
    assert!(
        t.write_page_msr(1, MSR_HYPERCALL, enabled(0x10), Ghost::assume_new())
            .0
    );
    assert_eq!(page_msrs(&t), (0, enabled(0x10)));
    let code = tlfs::hypercall_code(tlfs::VMCALL);
    assert_eq!(written(&t, 0x20).unwrap()[..code.len()], code);
    // hv writes the page before the VP directory's words take the MSR, so that a VP that reads
    // the MSR there finds the page written.
    assert_eq!(t.vps.hypercall_pages.borrow()[..], [(0x20, writes)]);
    assert_eq!(t.vps.word_writes.len(), writes + 1);
}

#[test]
fn a_hypercall_msr_write_that_the_child_cant_take_changes_nothing() {
    let mut t = table();
    // A reserved bit, and a page that the child maps read-only or not at all.
    for value in [enabled(0x10) | 4, enabled(0x11), enabled(0x12)] {
        assert!(
            !t.write_page_msr(1, MSR_HYPERCALL, value, Ghost::assume_new())
                .0
        );
    }
    assert_eq!(page_msrs(&t), (0, 0));
    assert!(t.vps.root.borrow().is_empty());
    // Once locked, the MSR takes nothing, not even the value that it holds.
    let locked = enabled(0x10) | LOCKED;
    assert!(
        t.write_page_msr(1, MSR_HYPERCALL, locked, Ghost::assume_new())
            .0
    );
    assert!(
        !t.write_page_msr(1, MSR_HYPERCALL, locked, Ghost::assume_new())
            .0
    );
    assert!(!t.write_page_msr(1, MSR_HYPERCALL, 0, Ghost::assume_new()).0);
    assert_eq!(page_msrs(&t), (0, locked));
}

/// The reference TSC MSR of child 1, as the VP directory holds it.
fn tsc_page_msr(t: &Table) -> u64 {
    t.vps.tsc_page_msrs[&1]
}

#[test]
fn a_reference_tsc_msr_write_sets_the_msr_and_writes_the_page_where_it_moves() {
    let mut t = table();
    let write = |t: &mut Table, value| {
        t.write_page_msr(1, MSR_REFERENCE_TSC, value, Ghost::assume_new())
            .0
    };
    assert!(write(&mut t, enabled(0x10)));
    assert_eq!(tsc_page_msr(&t), enabled(0x10));
    assert!(written(&t, 0x20).is_some());
    assert_eq!(page_msrs(&t), (0, 0));
    // Disabled, or enabled where it is, the page needs no write. A guest frame that the child
    // doesn't map takes no enabled page, but a disabled one.
    t.vps.root.borrow_mut().clear();
    assert!(write(&mut t, enabled(0x10)));
    assert!(write(&mut t, 0x10 << PAGE_SHIFT));
    assert!(!write(&mut t, enabled(0x12)));
    assert!(write(&mut t, 0x12 << PAGE_SHIFT));
    assert!(t.vps.root.borrow().is_empty());
    assert_eq!(tsc_page_msr(&t), 0x12 << PAGE_SHIFT);
}

#[test]
fn a_reference_tsc_msr_write_that_the_child_cant_take_changes_nothing() {
    let mut t = table();
    // A reserved bit, where the hypercall MSR's lock bit is too, and a page that the child maps
    // read-only or not at all.
    for value in [
        enabled(0x10) | 2,
        enabled(0x10) | 0x800,
        enabled(0x11),
        enabled(0x12),
    ] {
        assert!(
            !t.write_page_msr(1, MSR_REFERENCE_TSC, value, Ghost::assume_new())
                .0
        );
    }
    assert_eq!(tsc_page_msr(&t), 0);
    assert!(t.vps.root.borrow().is_empty());
}
