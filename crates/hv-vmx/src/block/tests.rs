// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use super::*;
use crate::caps::discover;
use crate::filter::Bitmaps;
use crate::fixtures::{NESTED, host};

/// A block under nested VMX, with a filter that intercepts only the MSRs it doesn't cover.
pub(super) fn block() -> (Caps, Block) {
    let caps = discover(&NESTED).unwrap();
    let bitmaps: &'static Bitmaps = Box::leak(Box::new(Bitmaps {
        io: [0; 1024],
        msr: [0; 512],
    }));
    // SAFETY: the test never hands the filter or the block to a processor.
    let block = unsafe {
        let filter = Filter::new(bitmaps, 0x30_0000);
        Block::new(&caps, host(), 0x40_0000, &filter)
    };
    (caps, block)
}

#[test]
fn a_new_block_holds_a_real_mode_guest() {
    let (_, block) = block();
    let reads = [
        (Reg::Rflags, 2),
        (Reg::Gpr(4), 0),
        (Reg::Selector(Segment::Cs), 0),
        (Reg::Limit(Segment::Ss), 0xffff),
        (Reg::Attributes(Segment::Cs), 0x9b),
        (Reg::Attributes(Segment::Ldtr), 0x82),
        (Reg::GdtrLimit, 0xffff),
    ];
    for (r, v) in reads {
        assert_eq!(block.read(r), v);
    }
    assert_eq!(block.vmcs.checked.controls.msr_bitmap, 0x30_2000);
}

#[test]
fn an_unusable_segment_reads_as_not_present() {
    let (_, mut block) = block();
    // The access rights that a VM exit may save for an unusable LDTR: bit 16 with P still set.
    block.vmcs.checked.guest.ldtr.access_rights = 0x1_0082;
    assert_eq!(block.read(Reg::Attributes(Segment::Ldtr)), 0x02);
}

#[test]
fn pending_debug_exceptions_read_in_the_abi_layout() {
    let (_, mut block) = block();
    // B0, B1, an enabled breakpoint (bit 12), BS, and RTM (bit 16): the ABI holds B0 to B3 and
    // SingleStep (bit 4) only.
    block.vmcs.checked.guest.pending_debug = 0x1_5003;
    assert_eq!(block.read(Reg::PendingDebug), 0x13);
}

/// `block()`, with the root's translation: an EPT at 2 MiB and VPID 1.
fn translated() -> (Caps, Block) {
    let (caps, mut block) = block();
    assert!(!block.vmcs.check(&caps));
    block.vmcs.checked.controls.eptp = 0x20_001e;
    block.vmcs.checked.controls.vpid = 1;
    assert!(block.vmcs.check(&caps));
    (caps, block)
}

#[test]
fn registers_read_back_what_was_written() {
    let (_, mut block) = block();
    let writes = [
        (Reg::Gpr(4), 0x7000),
        (Reg::Gpr(3), 0x1234),
        (Reg::Cr2, 0xdead_0000),
        (Reg::Dr(2), 0x10),
        (Reg::Selector(Segment::Gs), 0x18),
        (Reg::Limit(Segment::Gs), 0xffff_ffff),
        (Reg::GdtrLimit, 0x37),
    ];
    for (r, v) in writes {
        block.write(r, v);
    }
    for (r, v) in writes {
        assert_eq!(block.read(r), v);
    }
    assert_eq!(block.vmcs.unchecked.rsp, 0x7000);
    // A segment that isn't present is unusable, and reads back as written.
    block.write(Reg::Attributes(Segment::Ldtr), 0);
    assert_eq!(block.vmcs.checked.guest.ldtr.access_rights, 0x1_0000);
    assert_eq!(block.read(Reg::Attributes(Segment::Ldtr)), 0);
}

#[test]
fn an_ap_enters_at_its_sipi_vector_as_after_init() {
    // SDM Table 12-1 after INIT, then a SIPI with vector 9Ah: CS's attributes are 93h, a data
    // type, which VM entry allows with unrestricted guest.
    let (caps, mut block) = translated();
    for s in [
        Segment::Ss,
        Segment::Ds,
        Segment::Es,
        Segment::Fs,
        Segment::Gs,
    ] {
        block.write(Reg::Attributes(s), 0x93);
    }
    let writes = [
        (Reg::Selector(Segment::Cs), 0x9a00),
        (Reg::Base(Segment::Cs), 0x9_a000),
        (Reg::Limit(Segment::Cs), 0xffff),
        (Reg::Attributes(Segment::Cs), 0x93),
        (Reg::Attributes(Segment::Ldtr), 0x82),
        (Reg::Attributes(Segment::Tr), 0x8b),
        (Reg::Rip, 0),
        (Reg::Rflags, 0x2),
        (Reg::Efer, 0),
    ];
    for (r, v) in writes {
        block.write(r, v);
    }
    assert!(block.vmcs.check(&caps));
}

#[test]
fn a_single_step_trap_that_blocking_holds_back_is_single_step() {
    let (caps, mut block) = translated();
    // Blocking by STI, then RFLAGS.TF: VM entry needs the trap pending in BS, and no RFLAGS
    // write puts it there.
    block.vmcs.checked.guest.interruptibility = 1;
    block.write(Reg::Rflags, 0x302);
    assert_eq!(block.vmcs.checked.guest.pending_debug, 0);
    assert!(!block.vmcs.check(&caps));
    block.write(Reg::PendingDebug, 0x10);
    assert_eq!(block.vmcs.checked.guest.pending_debug, 0x4000);
    assert!(block.vmcs.check(&caps));
    block.write(Reg::Rflags, 0x202);
    assert!(!block.vmcs.check(&caps));
    block.write(Reg::PendingDebug, 0);
    assert!(block.vmcs.check(&caps));
}

#[test]
fn pending_debug_exceptions_take_the_abi_layout() {
    let (caps, mut block) = translated();
    // DR7 enables breakpoint 1 (L1); B0, B1, and SingleStep are pending.
    block.write(Reg::Dr7, 0x404);
    block.write(Reg::PendingDebug, 0x13);
    assert_eq!(block.vmcs.checked.guest.pending_debug, 0x5003);
    assert_eq!(block.read(Reg::PendingDebug), 0x13);
    assert!(block.vmcs.check(&caps));
    // Neither breakpoint is enabled any more, then breakpoint 0 is (G0).
    block.write(Reg::Dr7, 0x400);
    assert_eq!(block.vmcs.checked.guest.pending_debug, 0x4003);
    block.write(Reg::Dr7, 0x402);
    assert_eq!(block.vmcs.checked.guest.pending_debug, 0x5003);
    assert_eq!(block.read(Reg::PendingDebug), 0x13);
}
