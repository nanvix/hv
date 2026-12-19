// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use hv_virt::block::ControlBlock;
use hv_virt::exit::Exit;
use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::Tracked;

use super::complete;
use crate::block::{Block, GuestBits};
use crate::exits::Handled;
use crate::filter::{DEBUGCTL, EFER, EferExits, Filter, Kept, Maps};
use crate::vmcb::Vmcb;

/// EFER's SCE (bit 0), LME (8), LMA (10), and NXE (11): what the tests' VPs may set, and the EFER
/// of a guest in long mode.
const LONG: u64 = 0xd01;

/// #GP(0).
const GP: Handled = Handled::Raise {
    vector: 13,
    error_code: Some(0),
};

/// A block over a VMCB and maps that the test leaks, a child's if `child`, whose filter decides
/// `kept` for the accesses that it keeps and whose VP may set EFER's bits `efer`: a guest in 64-bit
/// code at RIP 1000h, with paging on and EFER `LONG`, RAX and RDX all ones.
fn block(kept: Kept, efer: u64, child: bool) -> Block {
    // SAFETY: the maps are integers, for which zero is a value.
    let maps: &'static Maps = Box::leak(Box::new(unsafe { core::mem::zeroed::<Maps>() }));
    // SAFETY: no processor reads the maps.
    let filter = unsafe { Filter::new(maps, 0x10_0000, kept) };
    // SAFETY: a VMCB is integers, for which zero is a value.
    let page = Box::into_raw(Box::new(unsafe { core::mem::zeroed::<Vmcb>() }));
    let bits = GuestBits { spec_ctrl: 0, efer };
    let mut b = Block::new(
        page as u64,
        page,
        Tracked::assume_new(),
        &filter,
        child,
        false,
        bits,
    );
    b.set_reg(Reg::Cr0, 0x8000_0011);
    b.set_reg(Reg::Efer, LONG);
    b.set_reg(Reg::Attributes(Name::Cs), 0x209b);
    b.set_reg(Reg::Rip, 0x1000);
    b.set_reg(Reg::Gpr(0), u64::MAX);
    b.set_reg(Reg::Gpr(2), u64::MAX);
    b
}

/// A filter's kept decisions: `read` and `write` for IA32_EFER, and `debugctl_write`.
fn kept(read: bool, write: bool, debugctl_write: bool) -> Kept {
    Kept {
        efer: EferExits { read, write },
        debugctl_write,
    }
}

/// A block whose filter lets IA32_EFER's accesses and IA32_DEBUGCTL's writes run natively.
fn native() -> Block {
    block(kept(false, false, false), LONG, false)
}

/// Runs a WRMSR of `value` to IA32_EFER in `b`, of 2 bytes.
fn write(b: &mut Block, value: u64) -> Handled {
    write_msr(b, EFER, value)
}

/// Runs a WRMSR of `value` to `msr` in `b`, of 2 bytes.
fn write_msr(b: &mut Block, msr: u32, value: u64) -> Handled {
    b.set_reg(Reg::Gpr(0), value & 0xffff_ffff);
    b.set_reg(Reg::Gpr(2), value >> 32);
    complete(b, msr, true, 2)
}

#[test]
fn other_msrs_exit() {
    let mut b = native();
    for msr in [
        0x10,
        0x1b,
        0x830,
        0xc000_0081,
        0xc001_0010,
        0xc001_1029,
        0x4000_0000,
    ] {
        for write in [false, true] {
            assert_eq!(
                complete(&mut b, msr, write, 2),
                Handled::Exit(Exit::Msr { msr, write })
            );
        }
    }
    assert_eq!(b.reg(Reg::Rip), 0x1000);
}

#[test]
fn efer_exits_where_the_policy_intercepts_it() {
    let mut b = block(kept(true, false, true), LONG, false);
    let read = Handled::Exit(Exit::Msr {
        msr: EFER,
        write: false,
    });
    assert_eq!(complete(&mut b, EFER, false, 2), read);
    assert_eq!(write(&mut b, LONG), Handled::Completed);
    let mut b = block(kept(false, true, true), LONG, false);
    assert_eq!(complete(&mut b, EFER, false, 2), Handled::Completed);
    let written = Handled::Exit(Exit::Msr {
        msr: EFER,
        write: true,
    });
    assert_eq!(write(&mut b, LONG), written);
    assert_eq!(b.reg(Reg::Rip), 0x1002);
}

#[test]
fn a_read_returns_efer_in_edx_eax() {
    let mut b = native();
    assert_eq!(complete(&mut b, EFER, false, 2), Handled::Completed);
    assert_eq!((b.reg(Reg::Gpr(0)), b.reg(Reg::Gpr(2))), (LONG, 0));
    assert_eq!(b.reg(Reg::Rip), 0x1002);
}

#[test]
fn writes_fault_as_on_a_processor_with_the_vps_features() {
    // SVME, which hv hides; FFXSR, which the VP lacks; MBZ bits 9 and 32; LMA; and LME with
    // paging on.
    for value in [
        LONG | 0x1000,
        LONG | 0x4000,
        LONG | 0x200,
        LONG | 1 << 32,
        0x901,
        0xc01,
    ] {
        let mut b = native();
        assert_eq!(write(&mut b, value), GP, "{value:#x}");
        assert_eq!(
            (b.reg(Reg::Efer), b.reg(Reg::Rip)),
            (LONG, 0x1000),
            "{value:#x}"
        );
        assert!(!b.asid_flush(), "{value:#x}");
    }
}

#[test]
fn writes_complete_with_bits_7_to_1_reading_as_zero() {
    let mut b = native();
    assert_eq!(write(&mut b, LONG | 0xfe), Handled::Completed);
    assert_eq!((b.reg(Reg::Efer), b.reg(Reg::Rip)), (LONG, 0x1002));
    assert!(!b.asid_flush());
}

#[test]
fn a_write_that_changes_the_paging_mode_flushes() {
    let mut b = native();
    assert_eq!(write(&mut b, LONG & !0x800), Handled::Completed);
    assert_eq!(b.reg(Reg::Efer), 0x501);
    assert!(b.asid_flush());
    let mut b = native();
    b.set_reg(Reg::Cr0, 0x11);
    b.set_reg(Reg::Efer, 0);
    b.set_reg(Reg::Attributes(Name::Cs), 0x409b);
    assert_eq!(write(&mut b, 0x100), Handled::Completed);
    assert_eq!((b.reg(Reg::Efer), b.reg(Reg::Rip)), (0x100, 0x1002));
    assert!(b.asid_flush());
}

#[test]
fn debugctl_writes_exit_where_the_policy_intercepts_them() {
    let mut b = block(kept(false, false, true), LONG, false);
    let exit = Handled::Exit(Exit::Msr {
        msr: DEBUGCTL,
        write: true,
    });
    assert_eq!(write_msr(&mut b, DEBUGCTL, 2), exit);
    assert_eq!((b.reg(Reg::DebugCtl), b.reg(Reg::Rip)), (0, 0x1000));
}

#[test]
fn a_native_debugctl_write_takes_btf_alone() {
    let mut b = native();
    // The WRMSR retires with BTF as it was: clear, so a single step traps after it.
    b.set_reg(Reg::Rflags, 0x102);
    assert_eq!(write_msr(&mut b, DEBUGCTL, 2), Handled::Completed);
    assert_eq!((b.reg(Reg::DebugCtl), b.reg(Reg::Rip)), (2, 0x1002));
    assert_eq!(b.reg(Reg::PendingDebug), 0x10);
    assert_eq!(write_msr(&mut b, DEBUGCTL, 0), Handled::Completed);
    assert_eq!((b.reg(Reg::DebugCtl), b.reg(Reg::Rip)), (0, 0x1004));
    // LBR, a performance-monitoring pin bit, and a reserved bit: no block holds them.
    for value in [1, 3, 0x4, 1 << 32] {
        assert_eq!(write_msr(&mut b, DEBUGCTL, value), GP, "{value:#x}");
        assert_eq!(
            (b.reg(Reg::DebugCtl), b.reg(Reg::Rip)),
            (0, 0x1004),
            "{value:#x}"
        );
    }
}

#[test]
fn a_childs_native_debugctl_write_gains_no_bit() {
    let mut b = block(kept(false, false, false), LONG, true);
    assert_eq!(write_msr(&mut b, DEBUGCTL, 2), Handled::Unsupported);
    assert_eq!((b.reg(Reg::DebugCtl), b.reg(Reg::Rip)), (0, 0x1000));
    assert_eq!(write_msr(&mut b, DEBUGCTL, 0), Handled::Completed);
    assert_eq!((b.reg(Reg::DebugCtl), b.reg(Reg::Rip)), (0, 0x1002));
    assert_eq!(write_msr(&mut b, DEBUGCTL, 1), GP);
}
