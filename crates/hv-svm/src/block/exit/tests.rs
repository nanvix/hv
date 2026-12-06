// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use hv_hwspec::svm::caps::SvmCaps;
use hv_hwspec::svm::exit::{
    VMEXIT_CPUID, VMEXIT_EXCP0, VMEXIT_IOIO, VMEXIT_NMI, VMEXIT_SMI, VMEXIT_XSETBV,
};
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::event::{Injection, Plan};
use hv_virt::exit::{Exit, ExitInfo};
use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::Tracked;

use super::Route;
use crate::block::{Block, GuestBits};
use crate::filter::{EferExits, Filter, Maps};
use crate::step::{Armed, BS, TF, arm};
use crate::vmcb::Vmcb;

/// A processor with nested paging and long mode.
fn caps() -> SvmCaps {
    SvmCaps {
        revision: 1,
        nasid: 16,
        features: 1,
        long_mode: true,
        phys_width: 48,
        linear_width: 48,
        guest_phys_width: 48,
        cr4_supported: 0xf7_0fff,
        efer_supported: 0xd01,
    }
}

/// A block over a VMCB and maps that the test leaks, whose guest runs 64-bit code at CPL 0, at RIP
/// 1000h, and intercepts NMIs and the exceptions `exceptions`, and the VMCB.
fn block(exceptions: u32) -> (Block, *mut Vmcb) {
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
        (Reg::Attributes(Name::Ss), 0x93),
        (Reg::Rip, 0x1000),
    ] {
        b.set_reg(r, v);
    }
    b.set_intercepts(Intercepts {
        external_interrupt: false,
        nmi: true,
        hlt: false,
        mwait: false,
        monitor: false,
        pause: false,
        wbinvd: false,
        rdpmc: false,
        cr8: false,
        exceptions,
    });
    (b, page)
}

/// `b`'s exit with code `code`, EXITINFO1 `info1`, and EXITINTINFO `events`, routed with `bytes`.
fn route(
    b: &mut Block,
    page: *mut Vmcb,
    code: u64,
    info1: u64,
    events: u64,
    bytes: &[u8],
) -> Route {
    // SAFETY: the test owns the VMCB, which nothing else reaches while it writes.
    unsafe {
        let c = &mut (*page).control;
        (c.exit_code, c.exit_info1, c.exit_int_info) = (code, info1, events);
    }
    b.route(&caps(), None, bytes)
}

/// IRETQ, with the bytes that the step's classifier reads after it.
const IRETQ: [u8; 4] = [0x48, 0xcf, 0x90, 0x90];

/// `b`'s exit with code `code`, EXITINFO1 `info1`, and EXITINTINFO `events`, after an entry that
/// stepped its guest with `a`.
fn route_stepped(
    b: &mut Block,
    page: *mut Vmcb,
    a: Armed,
    code: u64,
    info1: u64,
    events: u64,
) -> Route {
    // SAFETY: the test owns the VMCB, which nothing else reaches while it writes.
    unsafe {
        let c = &mut (*page).control;
        (c.exit_code, c.exit_info1, c.exit_int_info) = (code, info1, events);
    }
    b.route(&caps(), Some(a), &[])
}
fn report(exit: Exit, insn_len: u8, interrupted: Option<Injection>, reason: u64) -> Route {
    Route::Report(ExitInfo {
        exit,
        insn_len,
        interrupted,
        reason: reason as u32,
    })
}

#[test]
fn an_instruction_exit_is_reported_with_its_length() {
    let (mut b, page) = block(0);
    let r = route(&mut b, page, VMEXIT_CPUID, 0, 0, &[0x0f, 0xa2]);
    assert_eq!(r, report(Exit::Cpuid, 2, None, VMEXIT_CPUID));
}

#[test]
fn an_exception_exits_only_where_the_block_intercepts_it() {
    let gp = VMEXIT_EXCP0 + 13;
    let exception = Exit::Exception {
        vector: 13,
        error_code: Some(0x18),
        payload: 0,
        software: false,
    };
    let (mut b, page) = block(1 << 13);
    assert_eq!(
        route(&mut b, page, gp, 0x18, 0, &[]),
        report(exception, 0, None, gp)
    );
    // The processor's word alone doesn't make an exit that the block didn't ask for.
    let (mut b, page) = block(0);
    assert_eq!(route(&mut b, page, gp, 0x18, 0, &[]), Route::PutBack);
}

#[test]
fn a_fault_that_the_backend_raises_exits_where_the_block_intercepts_it() {
    // XSETBV with CR4.OSXSAVE clear raises #UD, which the backend decides itself. EVENTINJ would
    // skip the block's #UD intercept, so the fault is the interface's exception exit at the
    // instruction where the block intercepts #UD, and the plan's injection otherwise.
    let ud = Exit::Exception {
        vector: 6,
        error_code: None,
        payload: 0,
        software: false,
    };
    let xsetbv = [0x0f, 0x01, 0xd1];
    let (mut b, page) = block(1 << 6);
    let r = route(&mut b, page, VMEXIT_XSETBV, 0, 0, &xsetbv);
    assert_eq!(r, report(ud, 0, None, VMEXIT_EXCP0 + 6));
    assert_eq!(b.controls.plan.inject, None);
    let (mut b, page) = block(0);
    let r = route(&mut b, page, VMEXIT_XSETBV, 0, 0, &xsetbv);
    assert_eq!(r, Route::Again { kick: true });
    let fault = Injection::Exception {
        vector: 6,
        error_code: None,
    };
    assert_eq!(b.controls.plan.inject, Some(fault));
}

#[test]
fn an_intercepted_double_fault_puts_the_block_back() {
    // #DF leaves the saved RIP undefined, which the events' records read.
    let (mut b, page) = block(1 << 8);
    assert_eq!(
        route(&mut b, page, VMEXIT_EXCP0 + 8, 0, 0, &[]),
        Route::PutBack
    );
}

#[test]
fn an_smi_plans_the_delivery_that_it_interrupted_again() {
    let (mut b, page) = block(0);
    let interrupt = Injection::Interrupt { vector: 0x30 };
    b.set_plan(Plan {
        inject: Some(interrupt),
        interrupt_window: false,
        nmi_window: false,
    });
    b.note_entry(false);
    // EXITINTINFO: a valid external interrupt to vector 30h.
    let r = route(&mut b, page, VMEXIT_SMI, 0, 0x8000_0030, &[]);
    assert_eq!(r, Route::Again { kick: true });
    assert_eq!(b.controls.plan.inject, Some(interrupt));
}

#[test]
fn the_kick_for_an_nmi_window_reports_the_window_open() {
    let (mut b, page) = block(0);
    b.set_plan(Plan {
        inject: None,
        interrupt_window: false,
        nmi_window: true,
    });
    b.note_entry(true);
    let r = route(&mut b, page, VMEXIT_NMI, 0, 0, &[]);
    assert_eq!(r, report(Exit::NmiWindow, 0, None, VMEXIT_NMI));
    // Without the kick, the NMI is hv's, which the interface reports.
    b.note_entry(false);
    assert_eq!(
        route(&mut b, page, VMEXIT_NMI, 0, 0, &[]),
        report(Exit::Nmi, 0, None, VMEXIT_NMI)
    );
}

#[test]
fn a_report_of_an_nmi_cut_short_unblocks_nmis() {
    let (mut b, page) = block(1 << 6);
    b.set_plan(Plan {
        inject: Some(Injection::Nmi),
        interrupt_window: false,
        nmi_window: false,
    });
    b.set_blocking(false, true);
    // The NMI's delivery raised a #UD, which the block intercepts, before its handler ran.
    let r = route(&mut b, page, VMEXIT_EXCP0 + 6, 0, 0x8000_0202, &[]);
    let ud = Exit::Exception {
        vector: 6,
        error_code: None,
        payload: 0,
        software: false,
    };
    assert_eq!(r, report(ud, 0, Some(Injection::Nmi), VMEXIT_EXCP0 + 6));
    assert!(!b.interruptibility().nmi_blocked);
}

#[test]
fn a_step_over_the_iret_that_ends_a_blocked_nmi_unblocks_nmis_and_enters_again() {
    let (mut b, page) = block(0);
    b.set_blocking(false, true);
    let a = arm(&mut b, &IRETQ, true).unwrap();
    // The IRET completes: it pops RFLAGS without TF, and the step's trap sets BS.
    b.set_reg(Reg::Rflags, 0x202);
    b.set_reg(Reg::Dr6, BS);
    let r = route_stepped(&mut b, page, a, VMEXIT_EXCP0 + 1, 0, 0);
    assert_eq!(r, Route::Again { kick: true });
    assert_eq!((b.reg(Reg::Rflags), b.reg(Reg::Dr6)), (0x202, 0));
    assert!(!b.interruptibility().nmi_blocked);
    assert_eq!(b.controls.plan.inject, None);
}

#[test]
fn a_fault_that_only_the_step_intercepts_goes_to_the_guest_and_an_intercepted_one_exits() {
    // A #GP during the stepped IRET goes to the guest, as it would have without the step, and the
    // NMI stays blocked, since the IRET didn't complete.
    let (mut b, page) = block(0);
    b.set_blocking(false, true);
    let a = arm(&mut b, &IRETQ, true).unwrap();
    let r = route_stepped(&mut b, page, a, VMEXIT_EXCP0 + 13, 0x10, 0);
    assert_eq!(r, Route::Again { kick: true });
    let gp = Injection::Exception {
        vector: 13,
        error_code: Some(0x10),
    };
    assert_eq!(b.controls.plan.inject, Some(gp));
    assert!(b.interruptibility().nmi_blocked);
    assert_eq!(b.reg(Reg::Rflags) & TF, 0);
    // A block that intercepts #GP gets its exception exit instead.
    let (mut b, page) = block(1 << 13);
    b.set_blocking(false, true);
    let a = arm(&mut b, &IRETQ, true).unwrap();
    let exit = Exit::Exception {
        vector: 13,
        error_code: Some(0x10),
        payload: 0,
        software: false,
    };
    let r = route_stepped(&mut b, page, a, VMEXIT_EXCP0 + 13, 0x10, 0);
    assert_eq!(r, report(exit, 0, None, VMEXIT_EXCP0 + 13));
    assert_eq!(b.controls.plan.inject, None);
}

#[test]
fn a_fault_that_the_step_catches_beside_an_interrupted_delivery_puts_the_block_back() {
    // EXITINTINFO reports a #PF with error code 2 whose delivery the exit interrupted, and the step
    // caught a #GP that goes to the guest: both can't be the next entry's injection.
    let (mut b, page) = block(0);
    let a = arm(&mut b, &[0x90, 0x90, 0x90], false).unwrap();
    let events = 0x8000_0b0e | (2 << 32);
    let r = route_stepped(&mut b, page, a, VMEXIT_EXCP0 + 13, 0x10, events);
    assert_eq!(r, Route::PutBack);
}

#[test]
fn a_one_byte_in_or_out_needs_no_bytes() {
    // OUT DX, AL to port 3F8h at RIP 1000h: one byte, with nothing before its opcode for the LOCK
    // check to read. The two-byte form, with a prefix, needs its bytes.
    let (b, page) = block(0);
    let info1 = (0x3f8 << 16) | (1 << 4);
    for (next, needs) in [(0x1001, false), (0x1002, true)] {
        // SAFETY: the test owns the VMCB, which nothing else reaches while it writes.
        unsafe {
            let c = &mut (*page).control;
            (c.exit_code, c.exit_info1, c.exit_info2, c.exit_int_info) =
                (VMEXIT_IOIO, info1, next, 0);
        }
        assert_eq!(b.needs_bytes(), needs);
    }
}
