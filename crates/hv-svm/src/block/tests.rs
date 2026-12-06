// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;
use std::vec::Vec;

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

/// Every register, each with a distinct value that fills its width: the segments' attributes with
/// DPL 3 and bits 11:8 set.
fn registers() -> Vec<(Reg, u64)> {
    let mut regs = Vec::new();
    for n in 0..16 {
        regs.push((Reg::Gpr(n), 0x1111_0000_0000_0000 | u64::from(n)));
    }
    for n in 0..4 {
        regs.push((Reg::Dr(n), 0x2222_0000_0000_0000 | u64::from(n)));
    }
    let whole = [
        Reg::Rip,
        Reg::Rflags,
        Reg::Cr0,
        Reg::Cr2,
        Reg::Cr3,
        Reg::Cr4,
        Reg::Dr6,
        Reg::Dr7,
        Reg::Efer,
        Reg::Pat,
        Reg::DebugCtl,
        Reg::SysenterEsp,
        Reg::SysenterEip,
        Reg::GdtrBase,
        Reg::IdtrBase,
    ];
    for (i, r) in (0..).zip(whole) {
        regs.push((r, 0xfedc_ba98_7654_3210 ^ i));
    }
    regs.extend([
        (Reg::PendingDebug, 0x15),
        (Reg::SysenterCs, 0xabcd_1234),
        (Reg::GdtrLimit, 0xfffe),
        (Reg::IdtrLimit, 0x1234),
    ]);
    let names = [
        Name::Es,
        Name::Cs,
        Name::Ss,
        Name::Ds,
        Name::Fs,
        Name::Gs,
        Name::Ldtr,
        Name::Tr,
    ];
    for (i, n) in (0..).zip(names) {
        regs.extend([
            (Reg::Selector(n), 0xff00 | i),
            (Reg::Base(n), 0x1_0000_0000 * (i + 1)),
            (Reg::Limit(n), 0xffff_f000 | i),
            (Reg::Attributes(n), 0xc0f3 | (i << 8)),
        ]);
    }
    regs
}

#[test]
fn each_register_reads_back_what_was_written_and_nothing_else_changes() {
    let (mut b, _) = block();
    let regs = registers();
    for &(r, v) in &regs {
        b.write(r, v);
        assert_eq!(b.read(r), v, "{r:?}");
    }
    for &(r, v) in &regs {
        assert_eq!(b.read(r), v, "{r:?}");
    }
}

#[test]
fn the_vmcb_holds_what_the_processor_reads() {
    let (mut b, page) = block();
    b.write(Reg::Gpr(0), 1);
    b.write(Reg::Gpr(4), 2);
    b.write(Reg::SysenterCs, 0xabcd_0010);
    b.write(Reg::SysenterEsp, 0x1234_5678_9abc_def0);
    b.write(Reg::GdtrLimit, 0x1234);
    b.write(Reg::Attributes(Name::Ss), 0xcaf3);
    b.write(Reg::Attributes(Name::Cs), 0xa09b);
    // SAFETY: the test owns the page, and no block method runs meanwhile.
    let s = unsafe { &(*page).save };
    assert_eq!((s.rax, s.rsp), (1, 2));
    // VMLOAD and VMSAVE move SYSENTER_CS's bits 15:0 and SYSENTER_ESP's bits 31:0.
    assert_eq!((s.sysenter_cs, s.sysenter_esp), (0x10, 0x9abc_def0));
    assert_eq!(s.gdtr.limit, 0x1234);
    // Bits 15:12 move to bits 11:8, and bits 11:8 stay beside the VMCB; SS's DPL is the CPL.
    assert_eq!((s.ss.attributes, s.cpl, s.cs.attributes), (0xcf3, 3, 0xa9b));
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
