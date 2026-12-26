// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's run loop, written against the traits alone, on the mock backend.

mod mock;

use std::collections::BTreeSet;

use hv_virt::block::ControlBlock;
use hv_virt::caps::{Caps, Intercepts, Native, TimeBound};
use hv_virt::event::{Injection, debug_pending, plan};
use hv_virt::exit::{CrOp, Disposition, Exit, ExitInfo, HANDLED_LIMIT, route};
use hv_virt::filter::FilterPolicy;
use hv_virt::flush::Flush;
use hv_virt::guest::{Activity, CHILD_CR0, CHILD_CR4, CHILD_MCE, Owned, Reg};
use hv_virt::nested::Rights;
use hv_virt::processor::Processor;
use hv_virt::reflect::{RFLAGS_RF, Recorded, Reflection, reflection};

use vstd::prelude::Tracked;

use mock::{Block, Cpu, Filter, IF, Run};

/// What nested VMX under QEMU/WHPX offers (docs/nested-probe.md), with or without a halted
/// state.
fn caps(halt_state: bool) -> Caps {
    let none = Intercepts {
        external_interrupt: false,
        nmi: false,
        hlt: false,
        mwait: false,
        monitor: false,
        pause: false,
        wbinvd: false,
        rdpmc: false,
        cr8: false,
        exceptions: 0,
    };
    let forced = Intercepts {
        hlt: true,
        mwait: true,
        monitor: true,
        ..none
    };
    Caps {
        forced,
        available: Intercepts {
            external_interrupt: true,
            nmi: true,
            pause: true,
            rdpmc: true,
            cr8: true,
            exceptions: u32::MAX,
            ..forced
        },
        time_bound: TimeBound::ExternalInterrupt,
        halt_state,
        native: Native {
            rdtscp: true,
            invpcid: true,
            xsaves: true,
            user_wait: true,
        },
        apic_virtualization: false,
        posted_interrupts: false,
        shadowing: false,
        dirty_logging: false,
        phys_width: 46,
        max_vp_tag: 0xffff,
    }
}

/// A child's block: physical interrupts and NMIs end its runs (§4.4), #DB, #AC, RDPMC, CR8
/// accesses, and HLT exit, and hv owns the child's bits of CR0 and CR4, with MCE set.
fn child(id: u64) -> Block {
    let mut block = Block::for_child(id, caps(true).forced.for_child());
    block.set_cr_ownership(
        Owned {
            mask: CHILD_CR0,
            shadow: 0,
        },
        Owned {
            mask: CHILD_CR4 | CHILD_MCE,
            shadow: 0,
        },
    );
    block.set_reg(Reg::Cr4, CHILD_MCE);
    block
}

/// A root VP's block: the forced exits, and NMIs, which hv owns.
fn root_block(id: u64, caps: Caps) -> Block {
    Block::new(
        id,
        Intercepts {
            nmi: true,
            ..caps.forced
        },
    )
}

#[derive(Debug, PartialEq)]
enum Stop {
    /// An exit that hv doesn't handle itself.
    Exit(ExitInfo),
    /// hv returned the CPU to the root, which dispatches the VP again (DispatchVp's interrupted
    /// outcome).
    Yield,
    /// The VP waits in hv: its activity isn't enterable.
    Idle,
    /// The block fails the entry checks.
    Invalid,
    /// The guest shut down: an exception arose while it took a double fault.
    Shutdown,
}

/// A VP's events that wait in hv, across entries and dispatches: the delivery to redo first (one
/// that an exit interrupted, or an exception that hv reflects; the ABI's pending-interruption
/// register), a pending NMI, and the pending interrupts, a set of which hv injects the highest
/// vector first (the ABI's `AssertInterrupt`).
#[derive(Debug, Default, PartialEq)]
struct Pending {
    redo: Option<Injection>,
    nmi: bool,
    interrupts: BTreeSet<u8>,
}

impl Pending {
    fn interrupt(vector: u8) -> Self {
        Self {
            interrupts: BTreeSet::from([vector]),
            ..Self::default()
        }
    }
}

/// hv's loop on `cpu` for the VP of `block`, which is current there, with the VP's waiting events
/// `pending`: it plans the VP's events, checks the block, enters it, and handles the exits that
/// hv handles itself, reflecting the exceptions that it intercepts and the root's machine checks,
/// until an exit needs more. It returns a child's CPU to the root after an exception that
/// interrupted a delivery, and after `HANDLED_LIMIT` exits in a row that it handled.
fn run<P: Processor>(cpu: &mut P, block: &mut P::Block, pending: &mut Pending, root: bool) -> Stop {
    let mut handled = 0;
    loop {
        let p = plan(
            pending.redo,
            pending.nmi,
            pending.interrupts.last().copied(),
            block.interruptibility(),
            debug_pending(block.reg(Reg::PendingDebug), block.reg(Reg::Dr7)),
        );
        let fresh = if pending.redo.is_none() {
            p.inject
        } else {
            None
        };
        let held = if p.inject.is_none() {
            pending.redo
        } else {
            None
        };
        block.set_plan(p);
        if !block.activity().enterable(cpu.capabilities()) {
            return Stop::Idle;
        }
        if !cpu.check(block) {
            return Stop::Invalid;
        }
        let info = cpu.enter(block, Tracked::assume_new(), &mut Tracked::assume_new());
        match fresh {
            Some(Injection::Interrupt { vector }) => {
                pending.interrupts.remove(&vector);
            }
            Some(Injection::Nmi) => pending.nmi = false,
            _ => {}
        }
        pending.redo = info.interrupted.or(held);
        match route(info.exit, root, false, false, false, false) {
            Disposition::Deliver | Disposition::Drop => {}
            Disposition::Handle
                if matches!(
                    info.exit,
                    Exit::Exception { .. } | Exit::MachineCheck { .. }
                ) =>
            {
                let Reflection::Inject {
                    now,
                    after,
                    recorded,
                    to_root,
                } = reflection(info, recorded_by(block), root)
                else {
                    return Stop::Shutdown;
                };
                record(block, recorded);
                pending.redo = Some(now);
                match after.or(held) {
                    Some(Injection::Nmi) => pending.nmi = true,
                    Some(Injection::Interrupt { vector }) => {
                        pending.interrupts.insert(vector);
                    }
                    _ => {}
                }
                if to_root {
                    return Stop::Yield;
                }
            }
            Disposition::Handle => complete(block, info),
            Disposition::ToRoot if info.exit == Exit::Gated => return Stop::Yield,
            Disposition::Nmi if info.exit == Exit::Gated => {}
            Disposition::ToRoot if info.exit == Exit::Hlt => {
                skip(block, info.insn_len);
                return Stop::Exit(info);
            }
            _ => return Stop::Exit(info),
        }
        handled += 1;
        if !root && handled == HANDLED_LIMIT {
            return Stop::Yield;
        }
    }
}

/// The guest state of `block` that delivering an exception records.
fn recorded_by<B: ControlBlock>(block: &B) -> Recorded {
    Recorded {
        rflags: block.reg(Reg::Rflags),
        dr6: block.reg(Reg::Dr6),
        dr7: block.reg(Reg::Dr7),
        cr2: block.reg(Reg::Cr2),
    }
}

fn record<B: ControlBlock>(block: &mut B, r: Recorded) {
    block.set_reg(Reg::Rflags, r.rflags);
    block.set_reg(Reg::Dr6, r.dr6);
    block.set_reg(Reg::Dr7, r.dr7);
    block.set_reg(Reg::Cr2, r.cr2);
}

/// Completes an exit that hv handles: CPUID returns 0x1f in EAX and zeros elsewhere, and HLT
/// halts the VP, which then continues after the instruction. MSR, port, and CR accesses that the
/// partition's policy gives hv only move the VP past them: their emulation (root-vmx,
/// world-switch) is beyond this loop. The loop emulates no other exit, so it rejects them rather
/// than skip them as if it had.
fn complete<B: ControlBlock>(block: &mut B, info: ExitInfo) {
    match info.exit {
        Exit::Cpuid => {
            for (gpr, v) in [(0, 0x1f), (1, 0), (2, 0), (3, 0)] {
                block.set_reg(Reg::Gpr(gpr), v);
            }
        }
        Exit::Hlt => block.set_activity(Activity::Halted),
        Exit::Msr { .. } | Exit::PortIo { .. } | Exit::CrAccess { .. } => {}
        other => panic!("the test loop doesn't emulate {other:?}"),
    }
    skip(block, info.insn_len);
}

/// Moves the VP past the instruction that exited, which also ends its interrupt shadow: hv
/// completes a child's HLT so before the VMM gets it.
fn skip<B: ControlBlock>(block: &mut B, insn_len: u8) {
    let rip = block.reg(Reg::Rip);
    block.set_reg(Reg::Rip, rip.wrapping_add(u64::from(insn_len)));
    let nmi_blocked = block.interruptibility().nmi_blocked;
    block.set_blocking(false, nmi_blocked);
}

fn stop(exit: Exit, insn_len: u8) -> Stop {
    Stop::Exit(Run::exit(exit, insn_len).exit)
}

/// A root policy: writes to IA32_APIC_BASE (1Bh) and COM1's ports exit.
struct RootPolicy;

impl FilterPolicy for RootPolicy {
    fn msr_exits(&self, msr: u32, write: bool) -> bool {
        msr == 0x1b && write
    }

    fn port_exits(&self, port: u16) -> bool {
        (0x3f8..0x400).contains(&port)
    }
}

#[test]
fn the_filter_and_cr_ownership_decide_which_accesses_exit() {
    let filter = Filter::build(&RootPolicy);
    assert!(filter.msr(0x1b, true) && !filter.msr(0x1b, false));
    assert!(
        filter.msr(0x4000_0000, false),
        "an uncovered MSR always exits"
    );
    assert!(filter.port_io(0x3f6, 4) && !filter.port_io(0x3f0, 4));
    assert!(filter.port_io(0xffff, 2), "port I/O that wraps exits");
    let mut cpu = Cpu::new(0, caps(true));
    let mut root = root_block(0x1000, caps(true));
    root.set_filter(&filter);
    let vmxe = Owned {
        mask: 1 << 13,
        shadow: 0,
    };
    root.set_cr_ownership(Owned { mask: 0, shadow: 0 }, vmxe);
    cpu.load(&mut root);
    let apic_base = Exit::Msr {
        msr: 0x1b,
        write: true,
    };
    let com1 = Exit::PortIo {
        port: 0x3fe,
        size: 4,
        write: false,
        string: false,
        rep: false,
    };
    let cr4 = Exit::CrAccess {
        cr: 4,
        op: CrOp::Write { gpr: 0 },
    };
    cpu.script([apic_base, com1, cr4, Exit::Hypercall].map(|e| Run::exit(e, 2)));
    assert_eq!(
        run(&mut cpu, &mut root, &mut Pending::default(), true),
        stop(Exit::Hypercall, 2)
    );
    assert_eq!(root.reg(Reg::Rip), 6);
}

#[test]
fn a_block_moves_to_another_cpu_once_cleared() {
    let (mut cpu0, mut cpu1) = (Cpu::new(0, caps(true)), Cpu::new(1, caps(true)));
    let mut vp = child(0x1000);
    cpu0.load(&mut vp);
    cpu0.script([Run::exit(Exit::Hlt, 1)]);
    assert_eq!(
        run(&mut cpu0, &mut vp, &mut Pending::default(), false),
        stop(Exit::Hlt, 1)
    );
    assert!(vp.launched);
    cpu0.clear(&mut vp);
    assert_eq!((vp.cpu, vp.launched, cpu0.current), (None, false, None));
    cpu1.load(&mut vp);
    cpu1.script([Run::exit(Exit::Hlt, 1)]);
    assert_eq!(
        run(&mut cpu1, &mut vp, &mut Pending::default(), false),
        stop(Exit::Hlt, 1)
    );
    assert_eq!(
        (vp.cpu, vp.launched, cpu1.current),
        (Some(1), true, Some(0x1000))
    );
}

#[test]
fn hv_handles_cpuid_and_cr8_and_forwards_port_io() {
    let mut cpu = Cpu::new(0, caps(true));
    let mut vp = child(0x1000);
    vp.set_reg(Reg::Rip, 0x1000);
    cpu.load(&mut vp);
    let io = Exit::PortIo {
        port: 0x3f8,
        size: 1,
        write: true,
        string: false,
        rep: false,
    };
    let ac = Exit::Exception {
        vector: 17,
        error_code: Some(0),
        payload: 0,
        software: false,
    };
    let cr8 = Exit::CrAccess {
        cr: 8,
        op: CrOp::Write { gpr: 0 },
    };
    cpu.script([
        Run::exit(Exit::Cpuid, 2),
        Run::exit(ac, 0),
        Run::exit(cr8, 4),
        Run::exit(io, 1),
    ]);
    assert_eq!(
        run(&mut cpu, &mut vp, &mut Pending::default(), false),
        stop(io, 1)
    );
    assert_eq!((vp.reg(Reg::Gpr(0)), vp.reg(Reg::Rip)), (0x1f, 0x1006));
    assert_eq!(
        vp.injected,
        [Injection::Exception {
            vector: 17,
            error_code: Some(0)
        }]
    );
}

#[test]
fn a_blocked_interrupt_waits_for_its_window() {
    let mut cpu = Cpu::new(0, caps(true));
    let mut vp = child(0x1000);
    vp.set_reg(Reg::Rflags, 2);
    cpu.load(&mut vp);
    let window = Run {
        writes: vec![(Reg::Rflags, IF | 2)],
        ..Run::exit(Exit::InterruptWindow, 0)
    };
    cpu.script([window, Run::exit(Exit::Hlt, 1)]);
    let mut pending = Pending::interrupt(0x30);
    assert_eq!(
        run(&mut cpu, &mut vp, &mut pending, false),
        stop(Exit::Hlt, 1)
    );
    assert_eq!(pending, Pending::default());
    assert_eq!(vp.injected, [Injection::Interrupt { vector: 0x30 }]);
    assert_eq!(
        (vp.reg(Reg::Rip), vp.activity()),
        (1, Activity::Active),
        "hv completes a child's HLT before the VMM gets it"
    );
}

#[test]
fn an_nmi_that_an_exit_cut_short_goes_again_and_then_blocks_nmis() {
    let mut cpu = Cpu::new(0, caps(true));
    let mut vp = child(0x1000);
    cpu.load(&mut vp);
    let mut fault = Run::exit(
        Exit::NestedFault {
            gpa: 0x7000,
            access: Rights {
                read: false,
                write: true,
                execute: false,
            },
            linear: None,
            final_translation: true,
            reserved: false,
        },
        0,
    );
    fault.exit.interrupted = Some(Injection::Nmi);
    cpu.script([fault, Run::exit(Exit::Hlt, 1)]);
    let mut pending = Pending {
        nmi: true,
        ..Pending::default()
    };
    let Stop::Exit(info) = run(&mut cpu, &mut vp, &mut pending, false) else {
        panic!("the fault goes to the VMM");
    };
    assert_eq!(info.interrupted, Some(Injection::Nmi));
    assert!(!vp.interruptibility().nmi_blocked);
    assert_eq!(
        run(&mut cpu, &mut vp, &mut pending, false),
        stop(Exit::Hlt, 1)
    );
    assert_eq!(vp.injected, [Injection::Nmi, Injection::Nmi]);
    assert!(vp.interruptibility().nmi_blocked);
}

#[test]
fn an_interrupted_delivery_is_injected_again() {
    let mut cpu = Cpu::new(0, caps(true));
    let mut vp = child(0x1000);
    cpu.load(&mut vp);
    let interrupt = Injection::Interrupt { vector: 0x30 };
    let mut fault = Run::exit(
        Exit::NestedFault {
            gpa: 0x7000,
            access: Rights {
                read: false,
                write: true,
                execute: false,
            },
            linear: None,
            final_translation: true,
            reserved: false,
        },
        0,
    );
    fault.exit.interrupted = Some(interrupt);
    cpu.script([fault, Run::exit(Exit::Hlt, 1)]);
    let mut pending = Pending::interrupt(0x30);
    let Stop::Exit(info) = run(&mut cpu, &mut vp, &mut pending, false) else {
        panic!("the fault goes to the VMM");
    };
    assert_eq!(
        (info.interrupted, pending.redo),
        (Some(interrupt), Some(interrupt))
    );
    assert_eq!(
        run(&mut cpu, &mut vp, &mut pending, false),
        stop(Exit::Hlt, 1)
    );
    assert_eq!(vp.injected, [interrupt, interrupt]);
}

#[test]
fn an_exception_that_a_delivery_raised_returns_the_child_to_the_root_and_goes_first() {
    let mut cpu = Cpu::new(0, caps(true));
    let mut vp = child(0x1000);
    cpu.load(&mut vp);
    let interrupt = Injection::Interrupt { vector: 0x30 };
    let mut raised = Run::exit(
        Exit::Exception {
            vector: 17,
            error_code: Some(0),
            payload: 0,
            software: false,
        },
        0,
    );
    raised.exit.interrupted = Some(interrupt);
    cpu.script([
        raised,
        Run::exit(Exit::InterruptWindow, 0),
        Run::exit(Exit::Hlt, 1),
    ]);
    let mut pending = Pending::interrupt(0x30);
    assert_eq!(run(&mut cpu, &mut vp, &mut pending, false), Stop::Yield);
    let ac = Injection::Exception {
        vector: 17,
        error_code: Some(0),
    };
    assert_eq!(
        pending,
        Pending {
            redo: Some(ac),
            ..Pending::interrupt(0x30)
        }
    );
    assert_eq!(cpu.left(), 2, "hv doesn't enter the child again itself");
    assert_ne!(vp.reg(Reg::Rflags) & RFLAGS_RF, 0, "a fault sets RF");
    assert_eq!(
        run(&mut cpu, &mut vp, &mut pending, false),
        stop(Exit::Hlt, 1)
    );
    assert_eq!(vp.injected, [interrupt, ac, interrupt]);
}

#[test]
fn an_exception_keeps_the_interrupt_that_it_cut_short_beside_a_waiting_one() {
    let mut cpu = Cpu::new(0, caps(true));
    let mut vp = child(0x1000);
    vp.set_reg(Reg::Rflags, IF | 2);
    cpu.load(&mut vp);
    let redo = Injection::Interrupt { vector: 0x30 };
    let mut raised = Run::exit(
        Exit::Exception {
            vector: 17,
            error_code: Some(0),
            payload: 0,
            software: false,
        },
        0,
    );
    raised.exit.interrupted = Some(redo);
    cpu.script([raised]);
    let mut pending = Pending {
        redo: Some(redo),
        ..Pending::interrupt(0x40)
    };
    assert_eq!(run(&mut cpu, &mut vp, &mut pending, false), Stop::Yield);
    assert_eq!(pending.interrupts, BTreeSet::from([0x30, 0x40]));
}

#[test]
fn hv_returns_a_child_to_the_root_after_a_run_of_handled_exits() {
    let cpuids = || (0..=HANDLED_LIMIT).map(|_| Run::exit(Exit::Cpuid, 2));
    let mut cpu = Cpu::new(0, caps(true));
    let mut vp = child(0x1000);
    cpu.load(&mut vp);
    cpu.script(cpuids());
    assert_eq!(
        run(&mut cpu, &mut vp, &mut Pending::default(), false),
        Stop::Yield
    );
    assert_eq!(
        (cpu.left(), vp.reg(Reg::Rip)),
        (1, 2 * u64::from(HANDLED_LIMIT))
    );
    // The root has no other partition to return to.
    let mut cpu = Cpu::new(1, caps(true));
    let mut root = root_block(0x2000, caps(true));
    cpu.load(&mut root);
    cpu.script(cpuids());
    cpu.script([Run::exit(Exit::Hypercall, 3)]);
    assert_eq!(
        run(&mut cpu, &mut root, &mut Pending::default(), true),
        stop(Exit::Hypercall, 3)
    );
}

#[test]
fn a_gated_entry_runs_nothing_and_keeps_the_injection_for_later() {
    let mut cpu = Cpu::new(0, caps(true));
    let mut vp = child(0x1000);
    cpu.load(&mut vp);
    cpu.script([Run::exit(Exit::Gated, 0), Run::exit(Exit::Hlt, 1)]);
    let mut pending = Pending::interrupt(0x30);
    assert_eq!(run(&mut cpu, &mut vp, &mut pending, false), Stop::Yield);
    let interrupt = Injection::Interrupt { vector: 0x30 };
    assert_eq!(pending.redo, Some(interrupt));
    assert!(vp.injected.is_empty() && vp.entered.is_empty());
    assert!(!vp.launched, "a gated first entry leaves the block clear");
    assert_eq!(
        run(&mut cpu, &mut vp, &mut pending, false),
        stop(Exit::Hlt, 1)
    );
    assert_eq!(
        (vp.injected.as_slice(), vp.launched),
        ([interrupt].as_slice(), true)
    );
    // At the root, hv serves its mailbox and enters again.
    let mut cpu = Cpu::new(1, caps(true));
    let mut root = root_block(0x2000, caps(true));
    cpu.load(&mut root);
    cpu.script([Run::exit(Exit::Gated, 0), Run::exit(Exit::Hypercall, 3)]);
    assert_eq!(
        run(&mut cpu, &mut root, &mut Pending::default(), true),
        stop(Exit::Hypercall, 3)
    );
}

#[test]
fn flushes_drop_the_tags_they_name() {
    let mut cpu = Cpu::new(0, caps(true));
    let (mut a, mut b) = (child(0x1000), child(0x2000));
    a.set_translation(0xa000, 1);
    b.set_translation(0xb000, 2);
    for vp in [&mut a, &mut b] {
        cpu.load(vp);
        cpu.script([Run::exit(Exit::Hlt, 1)]);
        run(&mut cpu, vp, &mut Pending::default(), false);
    }
    assert_eq!(
        (&cpu.cached[..], &cpu.linear[..]),
        (&[0xa000, 0xb000][..], &[1, 2][..])
    );
    cpu.flush(Flush::Vp(1));
    assert_eq!(
        (&cpu.cached[..], &cpu.linear[..]),
        (&[0xa000, 0xb000][..], &[2][..])
    );
    cpu.flush(Flush::Partition(0xb000));
    assert_eq!(
        (&cpu.cached[..], &cpu.linear[..]),
        (&[0xa000][..], &[2][..])
    );
    cpu.flush(Flush::All);
    assert!(cpu.cached.is_empty() && cpu.linear.is_empty());
}

#[test]
fn hv_enters_only_blocks_that_pass_the_check() {
    let mut cpu = Cpu::new(0, caps(true));
    let mut vp = child(0x1000);
    vp.set_reg(Reg::Rflags, IF | 2);
    vp.set_reg(Reg::Rip, 0x8000_0000_0000);
    cpu.load(&mut vp);
    cpu.script([Run::exit(Exit::Hlt, 1)]);
    let mut pending = Pending::interrupt(0x30);
    assert_eq!(run(&mut cpu, &mut vp, &mut pending, false), Stop::Invalid);
    assert_eq!((vp.launched, cpu.left()), (false, 1));
    assert_eq!(
        pending,
        Pending::interrupt(0x30),
        "an interrupt that no entry delivered still waits"
    );
}

#[test]
fn a_dropped_exit_resumes_the_guest() {
    let mut cpu = Cpu::new(0, caps(true));
    let mut root = root_block(0x1000, caps(true));
    cpu.load(&mut root);
    cpu.script([Run::exit(Exit::Init, 0), Run::exit(Exit::Hypercall, 3)]);
    assert_eq!(
        run(&mut cpu, &mut root, &mut Pending::default(), true),
        stop(Exit::Hypercall, 3)
    );
}

#[test]
fn a_halted_root_resumes_halted_where_the_backend_can() {
    let mut cpu = Cpu::new(0, caps(true));
    let mut root = root_block(0x1000, caps(true));
    cpu.load(&mut root);
    cpu.script([Run::exit(Exit::Hlt, 1), Run::exit(Exit::Hypercall, 3)]);
    assert_eq!(
        run(&mut cpu, &mut root, &mut Pending::default(), true),
        stop(Exit::Hypercall, 3)
    );
    assert_eq!(root.entered, [Activity::Active, Activity::Halted]);

    let mut cpu = Cpu::new(0, caps(false));
    let mut root = root_block(0x1000, caps(false));
    cpu.load(&mut root);
    cpu.script([Run::exit(Exit::Hlt, 1)]);
    assert_eq!(
        run(&mut cpu, &mut root, &mut Pending::default(), true),
        Stop::Idle
    );
    assert_eq!(root.activity(), Activity::Halted);
}

#[test]
fn a_vp_that_waits_in_hv_keeps_its_delivery_to_redo() {
    let mut cpu = Cpu::new(0, caps(false));
    let mut root = root_block(0x1000, caps(false));
    root.set_reg(Reg::Rflags, IF | 2);
    cpu.load(&mut root);
    let delivery = Injection::Interrupt { vector: 0x30 };
    let mut hlt = Run {
        writes: vec![(Reg::Rflags, 2)],
        ..Run::exit(Exit::Hlt, 1)
    };
    hlt.exit.interrupted = Some(delivery);
    cpu.script([hlt]);
    let mut pending = Pending::interrupt(0x30);
    assert_eq!(run(&mut cpu, &mut root, &mut pending, true), Stop::Idle);
    assert_eq!(
        pending,
        Pending {
            redo: Some(delivery),
            ..Pending::default()
        }
    );
}

#[test]
fn the_root_takes_its_machine_check_and_a_childs_leaves_the_loop() {
    let mut cpu = Cpu::new(0, caps(true));
    let mut root = root_block(0x1000, caps(true));
    root.set_reg(Reg::Rflags, IF | 2);
    cpu.load(&mut root);
    // A machine check fails the entry that would have injected an interrupt: #MC goes first, and
    // the interrupt, which the guest never took, waits.
    cpu.script([
        Run::exit(Exit::MachineCheck { entry: true }, 0),
        Run::exit(Exit::Hypercall, 3),
    ]);
    let mut pending = Pending::interrupt(0x30);
    assert_eq!(
        run(&mut cpu, &mut root, &mut pending, true),
        stop(Exit::Hypercall, 3)
    );
    let mc = Injection::Exception {
        vector: 18,
        error_code: None,
    };
    assert_eq!(root.injected, [mc]);
    assert_eq!(pending, Pending::interrupt(0x30));

    let mut cpu = Cpu::new(0, caps(true));
    let mut vp = child(0x1000);
    cpu.load(&mut vp);
    let machine_check = Exit::MachineCheck { entry: false };
    cpu.script([Run::exit(machine_check, 0)]);
    assert_eq!(
        run(&mut cpu, &mut vp, &mut Pending::default(), false),
        stop(machine_check, 0)
    );
    assert!(vp.injected.is_empty(), "hv never reflects a child's #MC");
}
