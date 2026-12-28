// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use hv_hwspec::svm::caps::SvmCaps;
use hv_intrinsics::svm::Switch;
use hv_virt::block::ControlBlock;
use hv_virt::guest::Reg;
use vstd::prelude::Tracked;

use crate::block::{Block, GuestBits};
use crate::filter::{Filter, Maps};
use crate::fixtures::{KEPT, handle};
use crate::vmcb::Vmcb;

/// A block over a zeroed VMCB, which the test leaks, and the VMCB, on a processor that virtualizes
/// IA32_SPEC_CTRL if `spec_ctrl_virtualized`, and whose guest may set IA32_SPEC_CTRL's bits 2:0.
fn block_on(spec_ctrl_virtualized: bool) -> (Block, *mut Vmcb) {
    // SAFETY: a VMCB is integers, for which zero is a value.
    let page = Box::into_raw(Box::new(unsafe { core::mem::zeroed::<Vmcb>() }));
    // SAFETY: the maps are integers too.
    let maps: &'static Maps = Box::leak(Box::new(unsafe { core::mem::zeroed::<Maps>() }));
    // SAFETY: no processor reads the maps.
    let filter = unsafe { Filter::new(maps, 0x10_0000, KEPT) };
    let bits = GuestBits {
        spec_ctrl: 7,
        efer: 0xd01,
    };
    let perm = Tracked::assume_new();
    let b = Block::new(
        page as u64,
        page,
        perm,
        handle(),
        &filter,
        false,
        spec_ctrl_virtualized,
        bits,
    );
    (b, page)
}

/// A processor; `prepare_switch` reads its capabilities only in its precondition.
fn caps() -> SvmCaps {
    SvmCaps {
        revision: 1,
        nasid: 0x8000,
        features: 1,
        long_mode: true,
        phys_width: 48,
        linear_width: 48,
        guest_phys_width: 48,
        cr4_supported: 0x7ff,
        efer_supported: 0x1d01,
    }
}

/// A switch that the CPU's mitigations made, with hv's IA32_SPEC_CTRL 1 and every mitigation on.
fn switch() -> Switch {
    Switch {
        guest_spec_ctrl: 0,
        host_spec_ctrl: 1,
        guest_debugctl: 0,
        verw_selector: 0x10,
        spec_ctrl: true,
        debugctl: false,
        clear_divider: true,
        verw: true,
        fill_rsb: true,
        ibpb: true,
    }
}

#[test]
fn a_switch_takes_the_vps_spec_ctrl_from_its_home() {
    // Beside the VMCB, the trampoline loads the VP's value.
    let (mut b, _) = block_on(false);
    b.set_spec_ctrl(5);
    let mut s = switch();
    b.prepare_switch(&caps(), false, &mut s);
    assert_eq!(s.guest_spec_ctrl, 5);
    assert_eq!(
        (s.host_spec_ctrl, s.spec_ctrl, s.verw_selector),
        (1, true, 0x10)
    );
    assert!(s.clear_divider && s.verw && s.fill_rsb && s.ibpb);
    // In the VMCB, VMRUN loads it, and the trampoline leaves hv's in the MSR.
    let (mut b, _) = block_on(true);
    b.set_spec_ctrl(5);
    let mut s = switch();
    b.prepare_switch(&caps(), false, &mut s);
    assert_eq!(s.guest_spec_ctrl, 1);
}

#[test]
fn a_switch_loads_the_vps_debugctl_with_btf_clear_while_a_step_is_armed() {
    let (mut b, _) = block_on(false);
    let mut s = switch();
    b.prepare_switch(&caps(), false, &mut s);
    assert_eq!(
        (s.guest_debugctl, s.debugctl),
        (0, false),
        "hv's value: nothing to switch"
    );
    b.set_reg(Reg::DebugCtl, 0x2);
    b.prepare_switch(&caps(), false, &mut s);
    assert_eq!((s.guest_debugctl, s.debugctl), (0x2, true));
    b.prepare_switch(&caps(), true, &mut s);
    assert_eq!((s.guest_debugctl, s.debugctl), (0, false));
    assert_eq!(
        b.reg(Reg::DebugCtl),
        0x2,
        "the guest's own BTF stays in the view"
    );
}

#[test]
fn an_exit_takes_back_the_clear_of_btf_that_a_db_made() {
    let (mut b, _) = block_on(false);
    b.set_reg(Reg::DebugCtl, 0x2);
    let mut s = switch();
    b.prepare_switch(&caps(), false, &mut s);
    // The trampoline read BTF back set: the guest took no #DB.
    assert!(b.conclude_switch(&s, s.debugctl));
    assert_eq!(b.reg(Reg::DebugCtl), 0x2);
    // It read BTF back clear: a #DB in the guest cleared it.
    s.guest_debugctl = 0;
    assert!(b.conclude_switch(&s, s.debugctl));
    assert_eq!(b.reg(Reg::DebugCtl), 0);
}

#[test]
fn an_exit_takes_no_other_bit_of_debugctl_from_the_msr() {
    // LBR, BTF, FLBRI, and FPMCI in what the trampoline read back.
    let (mut b, _) = block_on(false);
    b.set_reg(Reg::DebugCtl, 0x2);
    let mut s = switch();
    b.prepare_switch(&caps(), false, &mut s);
    s.guest_debugctl = 0x1803;
    assert!(b.conclude_switch(&s, s.debugctl));
    assert_eq!(b.reg(Reg::DebugCtl), 0x2);
    // A VP whose value is 0 runs without the switch, and gains no bit whatever the switch holds.
    let (mut b, _) = block_on(false);
    let mut s = switch();
    b.prepare_switch(&caps(), false, &mut s);
    s.guest_debugctl = 0x3;
    assert!(b.conclude_switch(&s, s.debugctl));
    assert_eq!(b.reg(Reg::DebugCtl), 0);
}

#[test]
fn a_steps_run_takes_nothing_of_debugctl_back() {
    // The step's run had BTF clear without a switch, so the guest's own BTF stays.
    let (mut b, _) = block_on(false);
    b.set_reg(Reg::DebugCtl, 0x2);
    let mut s = switch();
    b.prepare_switch(&caps(), true, &mut s);
    assert!(!s.debugctl);
    let switched = s.debugctl;
    assert!(b.conclude_switch(&s, switched));
    assert_eq!(b.reg(Reg::DebugCtl), 0x2);
    // The run path carries the flag that it set across the run: a switch that came back saying
    // otherwise, with BTF read back clear, takes nothing back either.
    (s.debugctl, s.guest_debugctl) = (true, 0);
    assert!(b.conclude_switch(&s, switched));
    assert_eq!(b.reg(Reg::DebugCtl), 0x2);
}

#[test]
fn a_refused_exit_takes_nothing_of_debugctl_back() {
    // IA32_SPEC_CTRL came back with a bit that the block lacks: the run path puts the block back.
    let (mut b, _) = block_on(false);
    b.set_reg(Reg::DebugCtl, 0x2);
    let mut s = switch();
    b.prepare_switch(&caps(), false, &mut s);
    (s.guest_spec_ctrl, s.guest_debugctl) = (0x80, 0);
    assert!(!b.conclude_switch(&s, s.debugctl));
    assert_eq!(b.reg(Reg::DebugCtl), 0x2);
}

#[test]
fn an_exit_gives_back_the_vps_spec_ctrl_within_the_blocks_bits() {
    // The trampoline saved the guest's value.
    let (mut b, _) = block_on(false);
    b.set_spec_ctrl(1);
    let mut s = switch();
    s.guest_spec_ctrl = 6;
    assert!(b.conclude_switch(&s, s.debugctl));
    assert_eq!(b.spec_ctrl(), 6);
    // A value with another bit changes nothing.
    s.guest_spec_ctrl = 0x80;
    assert!(!b.conclude_switch(&s, s.debugctl));
    assert_eq!(b.spec_ctrl(), 6);
    // Without the switch, nothing moved.
    s.spec_ctrl = false;
    assert!(b.conclude_switch(&s, s.debugctl));
    assert_eq!(b.spec_ctrl(), 6);
}

#[test]
fn an_exit_checks_the_vmcbs_spec_ctrl_where_the_processor_virtualizes_it() {
    let (mut b, page) = block_on(true);
    let s = switch();
    // #VMEXIT saved the guest's value in the VMCB's SPEC_CTRL field.
    // SAFETY: the test owns the VMCB, which no processor uses.
    unsafe { (*page).save.spec_ctrl = 3 };
    assert!(b.conclude_switch(&s, s.debugctl));
    assert_eq!(b.spec_ctrl(), 3);
    // SAFETY: as above.
    unsafe { (*page).save.spec_ctrl = 0x400 };
    assert!(!b.conclude_switch(&s, s.debugctl));
}

#[test]
fn a_block_moves_the_vps_spec_ctrl_to_where_the_processor_keeps_it() {
    // From beside the VMCB into its field, which VMRUN then loads, and back.
    let (mut b, page) = block_on(false);
    b.set_spec_ctrl(5);
    b.adopt_spec_ctrl(true);
    // SAFETY: the test leaked the VMCB, and nothing else reaches it now.
    assert_eq!(unsafe { (*page).save.spec_ctrl }, 5);
    let mut s = switch();
    b.prepare_switch(&caps(), false, &mut s);
    assert_eq!(s.guest_spec_ctrl, 1);
    b.adopt_spec_ctrl(false);
    assert_eq!(b.spec_ctrl(), 5);
    let mut s = switch();
    b.prepare_switch(&caps(), false, &mut s);
    assert_eq!(s.guest_spec_ctrl, 5);
}
