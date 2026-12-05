// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;
use std::vec::Vec;

use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::Tracked;

use super::Block;
use crate::vmcb::Vmcb;

const NAMES: [Name; 8] = [
    Name::Es,
    Name::Cs,
    Name::Ss,
    Name::Ds,
    Name::Fs,
    Name::Gs,
    Name::Ldtr,
    Name::Tr,
];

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
    for (i, n) in (0..).zip(NAMES) {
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
    b.write(Reg::Attributes(Name::Ss), 0xcaf3);
    b.write(Reg::Attributes(Name::Cs), 0xa09b);
    b.write(Reg::GdtrLimit, 0x1234);
    // SAFETY: the test owns the page, and no block method runs meanwhile.
    let s = unsafe { &(*page).save };
    assert_eq!((s.rax, s.rsp), (1, 2));
    // VMLOAD and VMSAVE move SYSENTER_CS's bits 15:0 and SYSENTER_ESP's bits 31:0.
    assert_eq!((s.sysenter_cs, s.sysenter_esp), (0x10, 0x9abc_def0));
    // Bits 15:12 move to bits 11:8, and bits 11:8 stay beside the VMCB; SS's DPL is the CPL.
    assert_eq!((s.ss.attributes, s.cpl, s.cs.attributes), (0xcf3, 3, 0xa9b));
    assert_eq!(s.gdtr.limit, 0x1234);
}

#[test]
fn ss_dpl_is_the_cpl() {
    let (mut b, page) = block();
    b.write(Reg::Attributes(Name::Ss), 0xc093);
    // An exit at CPL 3 leaves SS's DPL bits unspecified, but writes the CPL.
    // SAFETY: as above.
    unsafe { (*page).save.cpl = 3 };
    assert_eq!(b.read(Reg::Attributes(Name::Ss)), 0xc0f3);
}
