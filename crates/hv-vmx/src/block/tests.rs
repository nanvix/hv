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
