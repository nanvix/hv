// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use hv_virt::block::ControlBlock;
use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::{Ghost, Tracked};

use crate::block::{Block, GuestBits};
use crate::filter::{EferExits, Filter, Maps};
use crate::vmcb::Vmcb;

/// A block in 64-bit mode at RIP 0x1000, over a VMCB that the test leaks, and the VMCB.
fn block() -> (Block, *mut Vmcb) {
    // SAFETY: a VMCB is integers, for which zero is a value.
    let page = Box::into_raw(Box::new(unsafe { core::mem::zeroed::<Vmcb>() }));
    // SAFETY: the maps are integers too.
    let maps: &'static Maps = Box::leak(Box::new(unsafe { core::mem::zeroed::<Maps>() }));
    let efer = EferExits {
        read: true,
        write: true,
    };
    // SAFETY: no processor reads the maps.
    let filter = unsafe { Filter::new(maps, 0x10_0000, efer) };
    let bits = GuestBits {
        spec_ctrl: 7,
        efer: 0xd01,
    };
    let mut b = Block::new(
        page as u64,
        page,
        Tracked::assume_new(),
        &filter,
        false,
        false,
        bits,
    );
    for (r, v) in [
        (Reg::Efer, 0x500),
        (Reg::Cr0, 0x8000_0011),
        (Reg::Cr4, 0x20),
        (Reg::Attributes(Name::Cs), 0x209b),
        (Reg::Rip, 0x1000),
        (Reg::Gpr(3), 7),
    ] {
        b.set_reg(r, v);
    }
    (b, page)
}

#[test]
fn a_block_put_back_reads_as_it_did_at_its_snapshot() {
    let (mut b, page) = block();
    let s = b.snapshot();
    // What an entry and a run change: the entry's record, RIP, a general register that the
    // trampoline brings back, and what #VMEXIT writes in the VMCB.
    b.note_entry(true);
    b.set_reg(Reg::Rip, 0x2000);
    b.set_reg(Reg::Gpr(3), 9);
    // SAFETY: the test owns the VMCB, which nothing else reaches while it writes.
    unsafe {
        (*page).control.exit_code = 0x7b;
        (*page).control.exit_info2 = 0x1002;
        (*page).save.rax = 5;
        (*page).save.cr2 = 0xdead_0000;
    }
    b.put_back(&s, Ghost::assume_new());
    assert_eq!((b.reg(Reg::Rip), b.reg(Reg::Gpr(3))), (0x1000, 7));
    assert_eq!((b.reg(Reg::Gpr(0)), b.reg(Reg::Cr2)), (0, 0));
    assert!(!b.kicked());
    // SAFETY: as above.
    let c = unsafe { (*page).control };
    assert_eq!((c.exit_code, c.exit_info2), (0, 0));
}
