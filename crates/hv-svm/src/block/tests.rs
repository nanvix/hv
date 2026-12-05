// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::Tracked;

use super::Block;
use crate::vmcb::{Segment, Vmcb};

/// A block over a zeroed VMCB, which the test leaks, and the VMCB.
fn block() -> (Block, *mut Vmcb) {
    // SAFETY: a VMCB is integers, for which zero is a value.
    let page = Box::into_raw(Box::new(unsafe { core::mem::zeroed::<Vmcb>() }));
    (Block::new(page as u64, page, Tracked::assume_new()), page)
}

#[test]
fn reads_each_register_from_where_the_block_holds_it() {
    let (mut b, page) = block();
    // SAFETY: the test owns the page, and no block method runs meanwhile.
    let s = unsafe { &mut (*page).save };
    (s.rax, s.rsp, s.rip, s.cr2, s.dr6, s.g_pat) = (1, 2, 3, 4, 5, 6);
    // The bits that VMLOAD and VMSAVE don't move aren't the MSRs'.
    (s.sysenter_cs, s.sysenter_esp) = (0xffff_0010, 0xffff_ffff_9abc_def0);
    s.gdtr.limit = 0x1_1234;
    s.cs = Segment {
        selector: 8,
        attributes: 0xa9b,
        limit: 0xffff_ffff,
        base: 0x1000,
    };
    (b.gprs[1], b.dr[3], b.pending_debug) = (7, 8, 0x15);
    (b.sysenter_cs_high, b.sysenter_esp_high, b.reserved[1]) = (0xabcd, 0x1234_5678, 5);
    let whole = [
        Reg::Gpr(0),
        Reg::Gpr(4),
        Reg::Rip,
        Reg::Cr2,
        Reg::Dr6,
        Reg::Pat,
    ];
    assert_eq!(whole.map(|r| b.read(r)), [1, 2, 3, 4, 5, 6]);
    let beside = [Reg::Gpr(1), Reg::Dr(3), Reg::PendingDebug];
    assert_eq!(beside.map(|r| b.read(r)), [7, 8, 0x15]);
    let sysenter = [Reg::SysenterCs, Reg::SysenterEsp, Reg::GdtrLimit];
    assert_eq!(
        sysenter.map(|r| b.read(r)),
        [0xabcd_0010, 0x1234_5678_9abc_def0, 0x1234]
    );
    // The VMCB's bits 11:8 are the view's 15:12, and the view's 11:8 are the block's.
    let n = Name::Cs;
    let cs = [
        Reg::Selector(n),
        Reg::Base(n),
        Reg::Limit(n),
        Reg::Attributes(n),
    ];
    assert_eq!(cs.map(|r| b.read(r)), [8, 0x1000, 0xffff_ffff, 0xa59b]);
}

#[test]
fn ss_dpl_is_the_cpl() {
    let (b, page) = block();
    // An exit at CPL 3 leaves SS's DPL bits unspecified, but writes the CPL.
    // SAFETY: as above.
    unsafe { ((*page).save.ss.attributes, (*page).save.cpl) = (0x093, 3) };
    assert_eq!(b.read(Reg::Attributes(Name::Ss)), 0xf3);
}
