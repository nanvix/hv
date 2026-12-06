// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::Tracked;

use super::{Armed, BS, TF, arm, disarm};
use crate::block::{Block, GuestBits};
use crate::filter::{EferExits, Filter, Maps};
use crate::vmcb::Vmcb;

const NONE: Intercepts = Intercepts {
    external_interrupt: false,
    nmi: true,
    hlt: false,
    mwait: false,
    monitor: false,
    pause: false,
    wbinvd: false,
    rdpmc: false,
    cr8: false,
    exceptions: 0,
};

/// RFLAGS with IF set.
const RFLAGS: u64 = 0x202;

/// DR6 with no condition reported.
const DR6: u64 = 0xffff_0ff0;

/// IRETQ, with the bytes that the classifier reads after it.
const IRETQ: [u8; 4] = [0x48, 0xcf, 0x90, 0x90];

/// A block over a VMCB and maps that the test leaks, whose guest runs 64-bit code with RFLAGS
/// `RFLAGS`, DR6 `DR6`, and an NMI blocked, and whose block intercepts `x`.
fn block(x: Intercepts) -> Block {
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
        spec_ctrl: 0,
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
        (Reg::Cr0, 0x8001_0033),
        (Reg::Cr4, 0x20),
        (Reg::Efer, 0xd01),
        (Reg::Attributes(Name::Cs), 0x209b),
        (Reg::Rflags, RFLAGS),
        (Reg::Dr6, DR6),
    ] {
        b.set_reg(r, v);
    }
    b.set_intercepts(x);
    b.set_blocking(false, true);
    b
}

fn nmi_blocked(b: &Block) -> bool {
    b.interruptibility().nmi_blocked
}

#[test]
fn a_step_refuses_what_it_must_not_run() {
    let mut b = block(NONE);
    // PUSHF would save the step's TF.
    assert_eq!(arm(&mut b, &[0x9c, 0x90, 0x90], false), None);
    // With the guest's own TF and BTF, clearing BTF would add a trap after a NOP, which isn't a
    // branch.
    b.set_reg(Reg::Rflags, RFLAGS | TF);
    b.set_reg(Reg::DebugCtl, 2);
    assert_eq!(arm(&mut b, &[0x90, 0x90, 0x90], false), None);
    assert_eq!((b.reg(Reg::Rflags), b.reg(Reg::Dr6)), (RFLAGS | TF, DR6));
    assert!(!b.iret_step());
    // An IRET is a control transfer, after which the guest's own branch trap comes anyway.
    assert!(arm(&mut b, &IRETQ, true).is_some());
    assert!(b.iret_step());
}

#[test]
fn disarm_puts_back_the_guests_own_tf_and_bs() {
    let mut b = block(NONE);
    b.set_reg(Reg::Dr6, DR6 | BS);
    let a = arm(&mut b, &IRETQ, true).unwrap();
    let armed = Armed {
        tf: false,
        loads_rflags: true,
        iret: true,
        dr6: DR6 | BS,
    };
    assert_eq!(a, armed);
    // The step's TF is set, and BS clear for its trap.
    assert_eq!((b.reg(Reg::Rflags), b.reg(Reg::Dr6)), (RFLAGS | TF, DR6));
    assert!(b.iret_step());
    disarm(&mut b, a);
    assert_eq!((b.reg(Reg::Rflags), b.reg(Reg::Dr6)), (RFLAGS, DR6 | BS));
    assert!(nmi_blocked(&b) && !b.iret_step());
}
