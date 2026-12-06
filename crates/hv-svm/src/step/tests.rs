// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::event::Injection;
use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::Tracked;

use super::{Armed, BS, Finished, TF, arm, disarm, finish};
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

/// SYSRETQ, with the bytes that the classifier reads after it.
const SYSRETQ: [u8; 4] = [0x48, 0x0f, 0x07, 0x90];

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

fn exception(vector: u8, error_code: Option<u32>) -> Finished {
    Finished::Deliver(Injection::Exception { vector, error_code })
}

fn nmi_blocked(b: &Block) -> bool {
    b.interruptibility().nmi_blocked
}

#[test]
fn an_iret_that_loads_tf_keeps_it_and_its_trap_unblocks_nmis() {
    let mut b = block(NONE);
    let a = arm(&mut b, &IRETQ, true).unwrap();
    let armed = Armed {
        tf: false,
        loads_rflags: true,
        sysret: false,
        iret: true,
        dr6: DR6,
    };
    assert_eq!(a, armed);
    assert_eq!(b.reg(Reg::Rflags), RFLAGS | TF);
    assert!(b.iret_step());
    // The IRET pops RFLAGS with TF set, and the step's trap sets BS.
    b.set_reg(Reg::Rflags, 0x303);
    b.set_reg(Reg::Dr6, DR6 | BS);
    assert_eq!(finish(&mut b, a, 0x41, 0, 0), Finished::Again);
    assert_eq!((b.reg(Reg::Rflags), b.reg(Reg::Dr6)), (0x303, DR6));
    assert!(!nmi_blocked(&b) && !b.iret_step());
}

#[test]
fn a_fault_goes_where_it_would_have_gone_and_keeps_nmis_blocked() {
    // A #GP that only the step intercepts goes to the guest, with its error code.
    let mut b = block(NONE);
    let a = arm(&mut b, &IRETQ, true).unwrap();
    assert_eq!(finish(&mut b, a, 0x4d, 0x10, 0), exception(13, Some(0x10)));
    assert_eq!((b.reg(Reg::Rflags), b.reg(Reg::Dr6)), (RFLAGS, DR6));
    assert!(nmi_blocked(&b) && !b.iret_step());
    // A #PF goes with its address in CR2, unless the block intercepts #PF.
    for (x, f, cr2) in [
        (NONE, exception(14, Some(2)), 0x7000),
        (
            Intercepts {
                exceptions: 1 << 14,
                ..NONE
            },
            Finished::Exit,
            0,
        ),
    ] {
        let mut b = block(x);
        let a = arm(&mut b, &IRETQ, true).unwrap();
        assert_eq!(finish(&mut b, a, 0x4e, 2, 0x7000), f);
        assert_eq!(b.reg(Reg::Cr2), cr2);
    }
}

#[test]
fn the_guests_own_debug_conditions_go_to_it() {
    // A data breakpoint (B0) beside the step's trap: the guest gets its #DB, without the step's BS,
    // or the block's #DB exit if it intercepts #DB. The IRET completed.
    let db = Intercepts {
        exceptions: 1 << 1,
        ..NONE
    };
    for (x, f) in [(NONE, exception(1, None)), (db, Finished::Exit)] {
        let mut b = block(x);
        let a = arm(&mut b, &IRETQ, true).unwrap();
        b.set_reg(Reg::Dr6, DR6 | BS | 1);
        assert_eq!(finish(&mut b, a, 0x41, 0, 0), f);
        assert_eq!(b.reg(Reg::Dr6), DR6 | 1);
        assert!(!nmi_blocked(&b));
    }
    // With the guest's own TF set, the trap is the guest's, BS and all.
    let mut b = block(NONE);
    b.set_reg(Reg::Rflags, RFLAGS | TF);
    let a = arm(&mut b, &[0x90, 0x90, 0x90], false).unwrap();
    b.set_reg(Reg::Dr6, DR6 | BS);
    assert_eq!(finish(&mut b, a, 0x41, 0, 0), exception(1, None));
    assert_eq!(
        (b.reg(Reg::Rflags), b.reg(Reg::Dr6)),
        (RFLAGS | TF, DR6 | BS)
    );
}

#[test]
fn a_sysret_that_loads_tf_makes_the_trap_the_guests_own() {
    // SYSRET loads TF from R11, and that TF traps before the target instruction, as the guest's own
    // would without the step: the trap keeps BS and goes to the guest, or to the block's #DB exit.
    let db = Intercepts {
        exceptions: 1 << 1,
        ..NONE
    };
    for (x, f) in [(NONE, exception(1, None)), (db, Finished::Exit)] {
        let mut b = block(x);
        let a = arm(&mut b, &SYSRETQ, false).unwrap();
        assert!(a.sysret && a.loads_rflags && !a.tf);
        b.set_reg(Reg::Rflags, RFLAGS | TF);
        b.set_reg(Reg::Dr6, DR6 | BS);
        assert_eq!(finish(&mut b, a, 0x41, 0, 0), f);
        assert_eq!(
            (b.reg(Reg::Rflags), b.reg(Reg::Dr6)),
            (RFLAGS | TF, DR6 | BS)
        );
    }
    // With TF clear in R11, the trap is the step's alone.
    let mut b = block(NONE);
    let a = arm(&mut b, &SYSRETQ, false).unwrap();
    b.set_reg(Reg::Rflags, RFLAGS);
    b.set_reg(Reg::Dr6, DR6 | BS);
    assert_eq!(finish(&mut b, a, 0x41, 0, 0), Finished::Again);
    assert_eq!((b.reg(Reg::Rflags), b.reg(Reg::Dr6)), (RFLAGS, DR6));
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
fn an_interrupt_at_the_root_ends_the_step_before_its_instruction() {
    let mut b = block(NONE);
    let a = arm(&mut b, &IRETQ, true).unwrap();
    assert_eq!(finish(&mut b, a, 0x60, 0, 0), Finished::Again);
    assert!(nmi_blocked(&b) && !b.iret_step());
    // A block that intercepts physical interrupts exits, as without the step.
    let mut b = block(Intercepts {
        external_interrupt: true,
        ..NONE
    });
    let a = arm(&mut b, &IRETQ, true).unwrap();
    assert_eq!(finish(&mut b, a, 0x60, 0, 0), Finished::Exit);
}

#[test]
fn disarm_puts_back_the_guests_own_tf_and_bs() {
    let mut b = block(NONE);
    b.set_reg(Reg::Dr6, DR6 | BS);
    let a = arm(&mut b, &IRETQ, true).unwrap();
    let armed = Armed {
        tf: false,
        loads_rflags: true,
        sysret: false,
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
