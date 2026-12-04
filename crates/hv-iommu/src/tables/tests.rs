// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::mem::VtdMem;
use crate::regs::sim::{HostFrames, host_clflush};

/// Entry `i` of the table at `table`, a host page.
fn entry(table: u64, i: u64) -> Entry128 {
    let at = (table + 16 * i) as *const u64;
    // SAFETY: the tests' tables are host pages that their allocator still holds.
    unsafe {
        Entry128 {
            lo: at.read_volatile(),
            hi: at.add(1).read_volatile(),
        }
    }
}

/// Memory for tables in host pages, which it reaches at their addresses, and which flushes its
/// writes if the host has `clflush`.
fn host_mem() -> VtdMem {
    // SAFETY: the tests' frames are host pages that only their tables use, and the memory
    // flushes only where CPUID reports `clflush`.
    unsafe { VtdMem::new(0, host_clflush()) }
}

#[test]
fn sends_every_requester_to_the_identity_domain() {
    let mut frames = HostFrames::new(2);
    let tables = Tables::new(host_mem(), &mut frames, 0x1234_5000, u64::MAX).unwrap();
    let root = tables.root();
    assert_eq!(frames.pages().len(), 2);
    let context = frames.pages().iter().copied().find(|&f| f != root).unwrap();
    for i in 0..256 {
        assert_eq!(entry(root, i), context::root_entry(context));
        assert_eq!(
            entry(context, i),
            context::context_entry(0x1234_5000, ROOT_DID)
        );
    }
}

#[test]
fn gives_frames_back_when_it_fails() {
    let mut frames = HostFrames::new(1);
    let r = Tables::new(host_mem(), &mut frames, 0x5000, u64::MAX);
    assert!(matches!(r, Err(OutOfMemory)));
    assert!(frames.pages().is_empty());
    // No host page lies below 4 KiB.
    let mut frames = HostFrames::new(2);
    let r = Tables::new(host_mem(), &mut frames, 0x5000, 0x1000);
    assert!(matches!(r, Err(OutOfMemory)));
    assert!(frames.pages().is_empty());
}
