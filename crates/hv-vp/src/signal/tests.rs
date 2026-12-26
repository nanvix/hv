// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use core::cell::RefCell;
use std::vec::Vec;

use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::event::{Injection, Interruptibility, Plan};
use hv_virt::guest::{Activity, Fixed, Owned, Reg, Segment};
use hv_virt::signal::ApSignal;

use super::latch::{Latch, Wait, park};
use super::{CODE_ATTRIBUTES, Local, Next, Pending, SEGMENT_ATTRIBUTES, apply};

const SIGNATURE: u32 = 0x000b_06a3;
const INIT: ApSignal = ApSignal::Init;

/// The state outside a control block, which counts its resets.
#[derive(Default)]
struct Resets(u32);

impl Local for Resets {
    fn init(&mut self) {
        self.0 += 1;
    }
}

/// A control block that only records the guest state, of the backend that runs the root: VMX's,
/// which fixes CR0.NE and CR4.VMXE, or SVM's where `SVM`, which fixes nothing.
struct Block<const SVM: bool = false> {
    regs: Vec<(Reg, u64)>,
    activity: Activity,
    blocking: (bool, bool),
    plan: Plan,
}

impl<const SVM: bool> ControlBlock for Block<SVM> {
    type Filter = ();

    fn fixed() -> Fixed {
        if SVM {
            Fixed {
                cr0: 0,
                cr4: 0,
                efer: 0,
            }
        } else {
            Fixed {
                cr0: 0x20,
                cr4: 0x2000,
                efer: 0,
            }
        }
    }

    fn syscall_in_block() -> bool {
        SVM
    }

    fn reg(&self, r: Reg) -> u64 {
        self.regs.iter().find(|e| e.0 == r).map_or(0, |e| e.1)
    }

    fn set_reg(&mut self, r: Reg, v: u64) {
        self.regs.retain(|e| e.0 != r);
        self.regs.push((r, v));
    }

    fn activity(&self) -> Activity {
        self.activity
    }

    fn set_activity(&mut self, a: Activity) {
        self.activity = a;
    }

    fn interruptibility(&self) -> Interruptibility {
        let interrupt_flag = self.reg(Reg::Rflags) & 0x200 != 0;
        let (shadow, nmi_blocked) = self.blocking;
        Interruptibility {
            interrupt_flag,
            shadow,
            nmi_blocked,
        }
    }

    fn set_blocking(&mut self, shadow: bool, nmi_blocked: bool) {
        self.blocking = (shadow, nmi_blocked);
    }

    fn set_plan(&mut self, p: Plan) {
        self.plan = p;
    }

    fn set_intercepts(&mut self, _: Intercepts) {}

    fn set_filter(&mut self, _: &()) {}

    fn cr_ownership(&self) -> (Owned, Owned) {
        (Owned { mask: 0, shadow: 0 }, Owned { mask: 0, shadow: 0 })
    }

    fn set_cr_ownership(&mut self, _: Owned, _: Owned) {}

    fn set_timer(&mut self, _: Option<u64>) {}

    fn nested_root(&self) -> u64 {
        0
    }

    fn vp_tag(&self) -> u64 {
        0
    }

    fn set_translation(&mut self, _: u64, _: u64) {}

    fn set_tsc_offset(&mut self, _: u64) {}
}

/// A root vCPU in 64-bit mode, here with caching disabled (CR0.CD and NW), NMIs blocked, and an
/// NMI to inject.
fn running() -> Block {
    let nmi = Plan {
        inject: Some(Injection::Nmi),
        interrupt_window: true,
        nmi_window: false,
    };
    let mut block = Block {
        regs: Vec::new(),
        activity: Activity::Active,
        blocking: (true, true),
        plan: nmi,
    };
    for (r, v) in [
        (Reg::Gpr(2), 9),
        (Reg::Rip, 0xffff_ffff_8100_0000),
        (Reg::Rflags, 0x246),
        (Reg::Cr0, 0xe005_0033),
        (Reg::Cr4, 0x0034_06f0),
        (Reg::Efer, 0xd01),
        (Reg::Pat, 0x0007_0406_0007_0406),
        (Reg::Selector(Segment::Cs), 0x10),
    ] {
        block.set_reg(r, v);
    }
    block
}

/// The same root vCPU under SVM.
fn running_under_svm() -> Block<true> {
    let block = running();
    Block {
        regs: block.regs,
        activity: block.activity,
        blocking: block.blocking,
        plan: block.plan,
    }
}

fn signal(block: &mut Block, bsp: bool, signals: &[ApSignal]) -> Next {
    apply(
        block,
        &mut Resets::default(),
        bsp,
        latch(signals),
        SIGNATURE,
        SEGMENT_ATTRIBUTES,
    )
}

/// The same under SVM, whose glue gives CS code attributes.
fn signal_under_svm(block: &mut Block<true>, bsp: bool, signals: &[ApSignal]) -> Next {
    apply(
        block,
        &mut Resets::default(),
        bsp,
        latch(signals),
        SIGNATURE,
        CODE_ATTRIBUTES,
    )
}

/// How many times applying `signals` at once resets the state outside the control block.
fn local_resets(bsp: bool, signals: &[ApSignal]) -> u32 {
    let mut local = Resets::default();
    apply(
        &mut running(),
        &mut local,
        bsp,
        latch(signals),
        SIGNATURE,
        SEGMENT_ATTRIBUTES,
    );
    local.0
}

fn latch(signals: &[ApSignal]) -> Pending {
    signals.iter().fold(Pending::NONE, |p, s| p.then(*s))
}

fn sipi(vector: u8) -> ApSignal {
    ApSignal::Sipi { vector }
}

fn cs<const SVM: bool>(block: &Block<SVM>) -> (u64, u64) {
    (
        block.reg(Reg::Selector(Segment::Cs)),
        block.reg(Reg::Base(Segment::Cs)),
    )
}

#[test]
fn init_resets_a_running_ap_to_the_init_state() {
    let mut block = running();
    assert_eq!(signal(&mut block, false, &[INIT]), Next::Park);
    assert_eq!(block.activity, Activity::WaitForSipi);
    let expected = [
        (Reg::Gpr(2), SIGNATURE as u64),
        (Reg::Rip, 0xfff0),
        (Reg::Rflags, 2),
        (Reg::Cr0, 0x6000_0030),
        (Reg::Cr4, 0x2000),
        (Reg::Dr6, 0xffff_0ff0),
        (Reg::Dr7, 0x400),
        (Reg::Efer, 0),
        (Reg::Pat, 0x0007_0406_0007_0406),
        (Reg::Base(Segment::Cs), 0xffff_0000),
        (Reg::Attributes(Segment::Cs), 0x93),
        (Reg::Attributes(Segment::Tr), 0x8b),
        (Reg::IdtrLimit, 0xffff),
    ];
    for (r, v) in expected {
        assert_eq!(block.reg(r), v, "{r:?}");
    }
    assert_eq!(block.blocking, (false, false));
    assert_eq!(block.plan.inject, None);
}

/// Under SVM, INIT leaves CR4 without VMXE, whose bit is reserved there, and CS an accessed
/// execute/read code segment, which SVM's entry checks accept in real mode, as the SIPI keeps it.
#[test]
fn under_svm_init_and_sipi_leave_a_code_segment_and_no_vmxe() {
    let mut block = running_under_svm();
    assert_eq!(signal_under_svm(&mut block, false, &[INIT]), Next::Park);
    assert_eq!(block.reg(Reg::Cr0), 0x6000_0030);
    assert_eq!(block.reg(Reg::Cr4), 0);
    assert_eq!(block.reg(Reg::Efer), 0);
    assert_eq!(block.reg(Reg::Attributes(Segment::Cs)), 0x9b);
    assert_eq!(
        signal_under_svm(&mut block, false, &[sipi(0x9a)]),
        Next::Enter
    );
    assert_eq!(cs(&block), (0x9a00, 0x9a000));
    assert_eq!(block.reg(Reg::Attributes(Segment::Cs)), 0x9b);
}

#[test]
fn init_drops_a_pending_single_step_trap() {
    let mut block = running();
    block.set_reg(Reg::PendingDebug, 0x10);
    signal(&mut block, false, &[INIT, sipi(0x9a)]);
    assert_eq!(block.activity, Activity::Active);
    assert_eq!(block.reg(Reg::PendingDebug), 0);
}

#[test]
fn init_at_an_ap_resets_the_state_outside_the_block_once() {
    assert_eq!(local_resets(false, &[INIT]), 1);
    assert_eq!(local_resets(false, &[INIT, sipi(0x9a), INIT]), 1);
    assert_eq!(local_resets(false, &[sipi(0x9a)]), 0);
    assert_eq!(local_resets(true, &[INIT]), 0);
}

#[test]
fn linux_starts_an_ap_with_init_and_two_sipis() {
    let mut block = running();
    for signals in [&[INIT][..], &[sipi(0x9a)], &[sipi(0x9a)]] {
        signal(&mut block, false, signals);
    }
    assert_eq!(block.activity, Activity::Active);
    assert_eq!(cs(&block), (0x9a00, 0x9_a000));
    assert_eq!(block.reg(Reg::Rip), 0);
}

#[test]
fn signals_latched_together_start_the_ap_once() {
    let mut block = running();
    assert_eq!(
        signal(&mut block, false, &[INIT, sipi(0x9a), sipi(0x9b)]),
        Next::Enter
    );
    assert_eq!(cs(&block), (0x9a00, 0x9_a000));
}

#[test]
fn a_sipi_at_a_running_vcpu_is_lost() {
    let mut block = running();
    assert_eq!(signal(&mut block, false, &[sipi(0x10)]), Next::Enter);
    assert_eq!(block.reg(Reg::Rip), 0xffff_ffff_8100_0000);
    assert_eq!(cs(&block), (0x10, 0));
}

#[test]
fn re_init_restarts_a_running_ap_at_the_new_vector() {
    let mut block = running();
    signal(&mut block, false, &[INIT, sipi(0x9a)]);
    assert_eq!(signal(&mut block, false, &[INIT]), Next::Park);
    assert_eq!(signal(&mut block, false, &[sipi(0x11)]), Next::Enter);
    assert_eq!(cs(&block), (0x1100, 0x1_1000));
}

#[test]
fn init_at_the_bsp_resets_the_platform_and_a_sipi_there_is_lost() {
    let mut block = running();
    assert_eq!(signal(&mut block, true, &[INIT, sipi(0x10)]), Next::Reset);
    assert_eq!(block.reg(Reg::Rip), 0xffff_ffff_8100_0000);
    assert_eq!(signal(&mut block, true, &[sipi(0x10)]), Next::Enter);
    assert_eq!(cs(&block), (0x10, 0));
}

#[test]
fn the_latch_keeps_the_last_init_and_the_first_sipi_after_it() {
    let signals = [sipi(1), INIT, sipi(2), sipi(3), INIT, sipi(4), sipi(5)];
    assert_eq!(
        latch(&signals),
        Pending {
            init: true,
            sipi: Some(4)
        }
    );
    assert_eq!(
        latch(&[sipi(1), sipi(2)]),
        Pending {
            init: false,
            sipi: Some(1)
        }
    );
    assert_eq!(
        latch(&[sipi(1), INIT]),
        Pending {
            init: true,
            sipi: None
        }
    );
    assert_eq!(latch(&[]), Pending::NONE);
}

/// Senders that latch one signal each time the parked CPU waits.
struct Senders(RefCell<Vec<ApSignal>>);

impl Wait for Senders {
    fn wait(&self, latch: &Latch) {
        latch.signal(self.0.borrow_mut().remove(0));
    }
}

#[test]
fn a_parked_ap_waits_through_init_and_starts_on_the_sipi() {
    let mut block = running();
    let mut local = Resets::default();
    let latch = Latch::new();
    let mut taker = latch.taker().expect("the taker is in");
    latch.signal(INIT);
    let senders = Senders(RefCell::new([INIT, sipi(0x9a)].into()));
    assert_eq!(
        park(
            &mut taker,
            &mut block,
            &mut local,
            false,
            SIGNATURE,
            SEGMENT_ATTRIBUTES,
            &senders
        ),
        Next::Enter
    );
    assert!(senders.0.borrow().is_empty());
    assert_eq!(cs(&block), (0x9a00, 0x9_a000));
    assert_eq!(local.0, 2);
    assert!(latch.is_empty());
}

#[test]
fn init_at_a_parked_bsp_resets_the_platform() {
    let mut block = running();
    let latch = Latch::new();
    let mut taker = latch.taker().expect("the taker is in");
    latch.signal(INIT);
    let senders = Senders(RefCell::new(Vec::new()));
    assert_eq!(
        park(
            &mut taker,
            &mut block,
            &mut Resets::default(),
            true,
            SIGNATURE,
            SEGMENT_ATTRIBUTES,
            &senders
        ),
        Next::Reset
    );
}
