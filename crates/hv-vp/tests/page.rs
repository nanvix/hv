// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The register page that hv writes from a VP's record, at hv-abi's offsets.

#[path = "../../hv-virt/tests/mock/mod.rs"]
#[allow(dead_code)]
mod mock;

use core::mem::offset_of;
use std::alloc::{Layout, alloc_zeroed};

use hv_abi_verus::register::RegisterName;
use hv_abi_verus::register::register_name as name;
use hv_abi_verus::run_page::{REGISTER_PAGE_VERSION, RegisterPage};
use hv_hypercall::page::Page;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::guest::{CHILD_CR0, CHILD_CR4, Owned};
use hv_vp::directory::Records;
use hv_vp::record::Record;
use hv_vp::vps::page::encode;
use hv_vp::vps::regs;
use vstd::prelude::Tracked;
use vstd::raw_ptr::PointsTo;

use mock::Block;

/// Test records: a record's areas at the start of each frame, which hv reaches at its address.
struct Heap;

impl Records<Record<Block>> for Heap {
    fn exec_page<T>(frame: u64) -> *mut T {
        frame as *mut T
    }

    unsafe fn take<T>(_: u64) -> Tracked<PointsTo<T>> {
        Tracked::assume_new()
    }
}

/// A new child's VP's record, with a zeroed XSAVE area that the test leaks.
fn record() -> Record<Block> {
    let intercepts = Intercepts {
        external_interrupt: false,
        nmi: false,
        hlt: false,
        mwait: false,
        monitor: false,
        pause: false,
        wbinvd: false,
        rdpmc: false,
        cr8: false,
        exceptions: 0,
    };
    let mut block = Block::for_child(0x1000, intercepts.for_child());
    let owned = |mask| Owned { mask, shadow: 0 };
    block.set_cr_ownership(owned(CHILD_CR0), owned(CHILD_CR4));
    let layout = Layout::from_size_align(4096, 4096).unwrap();
    // SAFETY: the layout has a nonzero size.
    let area = unsafe { alloc_zeroed(layout) } as u64;
    assert_ne!(area, 0);
    Record::new(
        block,
        Tracked::assume_new(),
        [0x30, 0x31],
        area,
        Tracked::assume_new(),
        0,
        Tracked::assume_new(),
        false,
    )
}

/// Register `k` after `first`.
fn nth(first: RegisterName, k: usize) -> u32 {
    first.0 + k as u32
}

#[test]
fn the_page_shows_each_register_as_a_read_gives_it_with_nothing_dirty() {
    let mut rec = record();
    let segment = |base: u128, limit: u128, selector: u128, attributes: u128| {
        base | limit << 64 | selector << 96 | attributes << 112
    };
    let writes = [
        (name::RAX.0, 0x1111),
        (nth(name::RAX, 15), 0xffff),
        (name::RIP.0, 0x1234),
        (name::RFLAGS.0, 0x202),
        (name::XMM0.0, 0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10),
        (nth(name::XMM0, 5), 5),
        (nth(name::ES, 3), segment(0, 0xffff, 0, 0x93)),
        (nth(name::ES, 1), segment(0x9_8000, 0xffff, 0x9800, 0x9b)),
        (name::CR8.0, 5),
        (name::DR7.0, 0x400),
        (name::INTERRUPT_STATE.0, 1),
    ];
    for (n, value) in writes {
        regs::write::<Block, Heap>(&mut rec, n, value);
    }
    let read = |n: u32| regs::read::<Block, Heap>(&rec, n);
    for (n, value) in writes {
        assert_eq!(read(n), value, "register {n:#x}");
    }
    let mut page: Page = [0xa5; 4096];
    encode::<Block, Heap>(&rec, u64::from(rec.cr8), &mut page);
    let u64_at = |off: usize| u64::from_le_bytes(page[off..off + 8].try_into().unwrap());
    let u128_at = |off: usize| u128::from_le_bytes(page[off..off + 16].try_into().unwrap());
    let version = u16::from_le_bytes(page[..2].try_into().unwrap());
    assert_eq!(version, REGISTER_PAGE_VERSION);
    assert_eq!(page[offset_of!(RegisterPage, is_valid)], 1);
    assert_eq!(page[offset_of!(RegisterPage, vtl)], 0);
    let dirty = offset_of!(RegisterPage, dirty);
    assert_eq!(page[dirty..dirty + 4], [0; 4]);
    for k in 0..16 {
        let off = offset_of!(RegisterPage, gp) + 8 * k;
        assert_eq!(u64_at(off), read(nth(name::RAX, k)) as u64);
    }
    assert_eq!(u64_at(offset_of!(RegisterPage, rip)), 0x1234);
    assert_eq!(u64_at(offset_of!(RegisterPage, rflags)), 0x202);
    assert_eq!(u64_at(offset_of!(RegisterPage, reserved)), 0);
    for k in 0..6 {
        let xmm = offset_of!(RegisterPage, xmm) + 16 * k;
        assert_eq!(u128_at(xmm), read(nth(name::XMM0, k)));
        let segment = offset_of!(RegisterPage, segments) + 16 * k;
        assert_eq!(u128_at(segment), read(nth(name::ES, k)));
    }
    let tail = [
        (offset_of!(RegisterPage, cr0), name::CR0),
        (offset_of!(RegisterPage, cr3), name::CR3),
        (offset_of!(RegisterPage, cr4), name::CR4),
        (offset_of!(RegisterPage, cr8), name::CR8),
        (offset_of!(RegisterPage, efer), name::EFER),
        (offset_of!(RegisterPage, dr7), name::DR7),
        (
            offset_of!(RegisterPage, pending_interruption),
            name::PENDING_INTERRUPTION,
        ),
        (
            offset_of!(RegisterPage, interrupt_state),
            name::INTERRUPT_STATE,
        ),
    ];
    for (off, n) in tail {
        assert_eq!(u64_at(off), read(n.0) as u64, "register {:#x}", n.0);
    }
    assert_eq!(u64_at(offset_of!(RegisterPage, emulation_hints)), 0);
    // The page's other bytes are as they were.
    let end = offset_of!(RegisterPage, reserved_end);
    assert!(page[end..].iter().all(|&b| b == 0xa5));
    // The CR8 that the page shows is the one that it's given: a stage B VP's TPR's class, which its
    // APIC side holds rather than its record. The other registers stay the record's.
    let before = page;
    encode::<Block, Heap>(&rec, 9, &mut page);
    let cr8 = offset_of!(RegisterPage, cr8);
    assert_eq!(page[cr8..cr8 + 8], 9u64.to_le_bytes());
    assert_eq!(page[..cr8], before[..cr8]);
    assert_eq!(page[cr8 + 8..], before[cr8 + 8..]);
}
