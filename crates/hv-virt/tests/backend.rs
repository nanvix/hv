// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's run loop, written against the traits alone, on the mock backend.

mod mock;

use hv_virt::block::ControlBlock;
use hv_virt::caps::{Caps, Intercepts, Native, TimeBound};
use hv_virt::event::{Injection, plan};
use hv_virt::exit::{CrOp, Disposition, Exit, ExitInfo, route};
use hv_virt::filter::FilterPolicy;
use hv_virt::flush::Flush;
use hv_virt::guest::{Activity, Owned, Reg};
use hv_virt::nested::Rights;
use hv_virt::processor::Processor;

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

/// A child's block: physical interrupts and NMIs end its runs (§4.4), and #DB and #AC exit.
fn child(id: u64) -> Block {
    Block::for_child(id, caps(true).forced.for_child())
}

#[derive(Debug, PartialEq)]
enum Stop {
    /// An exit that hv doesn't handle itself, with the delivery left to redo, if any.
    Exit(ExitInfo),
    /// The VP waits in hv: its activity isn't enterable. Like `Invalid`, it carries the delivery
    /// left to redo, if any, for the VP's next run.
    Idle(Option<Injection>),
    /// The block fails the entry checks.
    Invalid(Option<Injection>),
}

/// hv's loop on `cpu` for the VP of `block`, which is current there: it plans the VP's events,
/// checks the block, enters it, and handles the exits that hv handles itself, reflecting the
/// exceptions that it intercepts, until one needs more. `interrupt` is the VP's pending interrupt,
/// and `interrupted` the delivery to redo first: one that an earlier exit interrupted, or an
/// exception that hv reflects.
fn run<P: Processor>(
    cpu: &mut P,
    block: &mut P::Block,
    interrupt: &mut Option<u8>,
    mut interrupted: Option<Injection>,
    root: bool,
) -> Stop {
    loop {
        let p = plan(interrupted, false, *interrupt, block.interruptibility());
        let fresh = interrupted.is_none() && matches!(p.inject, Some(Injection::Interrupt { .. }));
        let held = if p.inject.is_none() {
            interrupted
        } else {
            None
        };
        block.set_plan(p);
        if !block.activity().enterable(cpu.capabilities()) {
            return Stop::Idle(interrupted);
        }
        if !cpu.check(block) {
            return Stop::Invalid(interrupted);
        }
        let info = cpu.enter(block);
        if fresh {
            *interrupt = None;
        }
        interrupted = info.interrupted.or(held);
        match route(info.exit, root, false, false) {
            Disposition::Deliver | Disposition::Drop => {}
            Disposition::Handle => match info.exit {
                // Combining an exception with the delivery that it cut short is beyond this loop,
                // so `complete` rejects that case.
                Exit::Exception {
                    vector, error_code, ..
                } if interrupted.is_none() => {
                    interrupted = Some(Injection::Exception { vector, error_code });
                }
                _ => complete(block, info),
            },
            Disposition::ToRoot if info.exit == Exit::Hlt => {
                skip(block, info.insn_len);
                return Stop::Exit(ExitInfo {
                    interrupted,
                    ..info
                });
            }
            _ => {
                return Stop::Exit(ExitInfo {
                    interrupted,
                    ..info
                });
            }
        }
    }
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
    let mut root = Block::new(0x1000, caps(true).forced);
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
        run(&mut cpu, &mut root, &mut None, None, true),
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
        run(&mut cpu0, &mut vp, &mut None, None, false),
        stop(Exit::Hlt, 1)
    );
    assert!(vp.launched);
    cpu0.clear(&mut vp);
    assert_eq!((vp.cpu, vp.launched, cpu0.current), (None, false, None));
    cpu1.load(&mut vp);
    cpu1.script([Run::exit(Exit::Hlt, 1)]);
    assert_eq!(
        run(&mut cpu1, &mut vp, &mut None, None, false),
        stop(Exit::Hlt, 1)
    );
    assert_eq!(
        (vp.cpu, vp.launched, cpu1.current),
        (Some(1), true, Some(0x1000))
    );
}

#[test]
fn hv_handles_cpuid_and_forwards_port_io() {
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
    cpu.script([
        Run::exit(Exit::Cpuid, 2),
        Run::exit(ac, 0),
        Run::exit(io, 1),
    ]);
    assert_eq!(run(&mut cpu, &mut vp, &mut None, None, false), stop(io, 1));
    assert_eq!((vp.reg(Reg::Gpr(0)), vp.reg(Reg::Rip)), (0x1f, 0x1002));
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
    let mut interrupt = Some(0x30);
    assert_eq!(
        run(&mut cpu, &mut vp, &mut interrupt, None, false),
        stop(Exit::Hlt, 1)
    );
    assert_eq!(interrupt, None);
    assert_eq!(vp.injected, [Injection::Interrupt { vector: 0x30 }]);
    assert_eq!(
        (vp.reg(Reg::Rip), vp.activity()),
        (1, Activity::Active),
        "hv completes a child's HLT before the VMM gets it"
    );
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
        },
        0,
    );
    fault.exit.interrupted = Some(interrupt);
    cpu.script([fault, Run::exit(Exit::Hlt, 1)]);
    let Stop::Exit(info) = run(&mut cpu, &mut vp, &mut Some(0x30), None, false) else {
        panic!("the fault goes to the VMM");
    };
    assert_eq!(info.interrupted, Some(interrupt));
    assert_eq!(
        run(&mut cpu, &mut vp, &mut None, info.interrupted, false),
        stop(Exit::Hlt, 1)
    );
    assert_eq!(vp.injected, [interrupt, interrupt]);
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
        run(&mut cpu, vp, &mut None, None, false);
    }
    assert_eq!(cpu.cached, [0xa000, 0xb000]);
    cpu.flush(Flush::Vp(1));
    assert_eq!(cpu.cached, [0xa000, 0xb000]);
    cpu.flush(Flush::Partition(0xa000));
    assert_eq!(cpu.cached, [0xb000]);
    cpu.flush(Flush::All);
    assert!(cpu.cached.is_empty());
}

#[test]
fn hv_enters_only_blocks_that_pass_the_check() {
    let mut cpu = Cpu::new(0, caps(true));
    let mut vp = child(0x1000);
    vp.set_reg(Reg::Rflags, IF | 2);
    vp.set_reg(Reg::Rip, 0x8000_0000_0000);
    cpu.load(&mut vp);
    cpu.script([Run::exit(Exit::Hlt, 1)]);
    let mut interrupt = Some(0x30);
    assert_eq!(
        run(&mut cpu, &mut vp, &mut interrupt, None, false),
        Stop::Invalid(None)
    );
    assert_eq!((vp.launched, cpu.left()), (false, 1));
    assert_eq!(
        interrupt,
        Some(0x30),
        "an interrupt that no entry delivered still waits"
    );
}

#[test]
fn a_dropped_exit_resumes_the_guest() {
    let mut cpu = Cpu::new(0, caps(true));
    let mut root = Block::new(0x1000, caps(true).forced);
    cpu.load(&mut root);
    cpu.script([Run::exit(Exit::Init, 0), Run::exit(Exit::Hypercall, 3)]);
    assert_eq!(
        run(&mut cpu, &mut root, &mut None, None, true),
        stop(Exit::Hypercall, 3)
    );
}

#[test]
fn a_halted_root_resumes_halted_where_the_backend_can() {
    let mut cpu = Cpu::new(0, caps(true));
    let mut root = Block::new(0x1000, caps(true).forced);
    cpu.load(&mut root);
    cpu.script([Run::exit(Exit::Hlt, 1), Run::exit(Exit::Hypercall, 3)]);
    assert_eq!(
        run(&mut cpu, &mut root, &mut None, None, true),
        stop(Exit::Hypercall, 3)
    );
    assert_eq!(root.entered, [Activity::Active, Activity::Halted]);

    let mut cpu = Cpu::new(0, caps(false));
    let mut root = Block::new(0x1000, caps(false).forced);
    cpu.load(&mut root);
    cpu.script([Run::exit(Exit::Hlt, 1)]);
    assert_eq!(
        run(&mut cpu, &mut root, &mut None, None, true),
        Stop::Idle(None)
    );
    assert_eq!(root.activity(), Activity::Halted);
}

#[test]
fn a_vp_that_waits_in_hv_keeps_its_delivery_to_redo() {
    let mut cpu = Cpu::new(0, caps(false));
    let mut root = Block::new(0x1000, caps(false).forced);
    root.set_reg(Reg::Rflags, IF | 2);
    cpu.load(&mut root);
    let delivery = Injection::Interrupt { vector: 0x30 };
    let mut hlt = Run {
        writes: vec![(Reg::Rflags, 2)],
        ..Run::exit(Exit::Hlt, 1)
    };
    hlt.exit.interrupted = Some(delivery);
    cpu.script([hlt]);
    let mut interrupt = Some(0x30);
    assert_eq!(
        run(&mut cpu, &mut root, &mut interrupt, None, true),
        Stop::Idle(Some(delivery))
    );
    assert_eq!(interrupt, None);
}
