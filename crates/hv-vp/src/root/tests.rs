// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use core::array;
use std::vec::Vec;

use hv_partition::root::cpuid::{self, Regs};
use hv_partition::root::cr::CR0_OWNED;
use hv_partition::root::io::{self, Pm1};
use hv_partition::root::msr;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::event::{Injection, Interruptibility, Plan};
use hv_virt::exit::{CrOp, Exit, ExitInfo};
use hv_virt::guest::{Activity, Fixed, Owned, Reg, Segment};

use super::{Next, Platform, Policy, SmiRegs, complete, handle};

/// A control block that only records the guest state.
pub(super) struct Block {
    regs: Vec<(Reg, u64)>,
    activity: Activity,
    blocking: (bool, bool),
    cr0_owned: Owned,
}

impl ControlBlock for Block {
    type Filter = ();

    fn fixed() -> Fixed {
        Fixed {
            cr0: 0x20,
            cr4: 0x2000,
            efer: 0,
        }
    }

    fn syscall_in_block() -> bool {
        false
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
        let (shadow, nmi_blocked) = self.blocking;
        Interruptibility {
            interrupt_flag: self.reg(Reg::Rflags) & 0x200 != 0,
            shadow,
            nmi_blocked,
        }
    }

    fn set_blocking(&mut self, shadow: bool, nmi_blocked: bool) {
        self.blocking = (shadow, nmi_blocked);
    }

    fn set_plan(&mut self, _: Plan) {}

    fn set_intercepts(&mut self, _: Intercepts) {}

    fn set_filter(&mut self, _: &()) {}

    fn cr_ownership(&self) -> (Owned, Owned) {
        (self.cr0_owned, Owned { mask: 0, shadow: 0 })
    }

    fn set_cr_ownership(&mut self, cr0: Owned, _: Owned) {
        self.cr0_owned = cr0;
    }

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

/// A CPU that answers CPUID with all ones and records what hv does on the root's behalf.
#[derive(Default)]
struct Cpu {
    refuse_msrs: bool,
    input: u32,
    log: Vec<&'static str>,
    out: Vec<(u16, u32, u32)>,
    config: Vec<(u16, u32, Option<u32>)>,
    smi: Vec<(u16, u32, bool, SmiRegs)>,
    answer: Option<SmiRegs>,
    xcr0: Option<u64>,
}

impl Platform for Cpu {
    fn cpuid(&mut self, _: u32, _: u32) -> Regs {
        self.log.push("cpuid");
        Regs {
            eax: !0,
            ebx: !0,
            ecx: !0,
            edx: !0,
        }
    }

    fn write_msr(&mut self, _: u32, _: u64) -> bool {
        self.log.push("wrmsr");
        !self.refuse_msrs
    }

    fn read_msr(&mut self, _: u32) -> Option<u64> {
        self.log.push("rdmsr");
        (!self.refuse_msrs).then_some(MSR_VALUE)
    }

    fn xsetbv(&mut self, value: u64) {
        self.xcr0 = Some(value);
    }

    fn wbinvd(&mut self) {
        self.log.push("wbinvd");
    }

    fn port_in(&mut self, _: u16, _: u32) -> u32 {
        self.input
    }

    fn port_out(&mut self, port: u16, size: u32, value: u32) {
        self.out.push((port, size, value));
    }

    fn config_port(&mut self, port: u16, size: u32, write: Option<u32>) -> u32 {
        self.config.push((port, size, write));
        self.input
    }

    fn smi(&mut self, port: u16, size: u32, write: bool, regs: SmiRegs) -> SmiRegs {
        self.smi.push((port, size, write, regs));
        self.answer.unwrap_or(regs)
    }
}

pub(super) const GP: Next = Next::Enter {
    raise: Some(Injection::Exception {
        vector: 13,
        error_code: Some(0),
    }),
};

const UD: Next = Next::Enter {
    raise: Some(Injection::Exception {
        vector: 6,
        error_code: None,
    }),
};

pub(super) const ENTER: Next = Next::Enter { raise: None };

/// What the CPU's RDMSR reads, where it takes one.
const MSR_VALUE: u64 = 0x0123_4567_89ab_cdef;

pub(super) const RIP: u64 = 0xffff_ffff_8100_0000;

/// A root VP in 64-bit mode, in an STI shadow.
pub(super) fn root() -> Block {
    let mut block = Block {
        regs: Vec::new(),
        activity: Activity::Active,
        blocking: (true, false),
        cr0_owned: Owned {
            mask: CR0_OWNED,
            shadow: 0x8000_0021,
        },
    };
    for (r, v) in [
        (Reg::Rip, RIP),
        (Reg::Rflags, 0x246),
        (Reg::Cr0, 0x8005_0033),
        (Reg::Cr4, 0x0034_06f0),
        (Reg::Efer, 0xd01),
        (Reg::Attributes(Segment::Cs), 0xa09b),
    ] {
        block.set_reg(r, v);
    }
    block
}

fn policy() -> Policy {
    let config = cpuid::Config {
        hide_monitor: false,
        rdtscp: true,
        invpcid: true,
        xsaves: true,
        user_wait: true,
        hide_cet: false,
        hide_tsc_msrs: false,
        hide_rdseed: false,
        cap_addresses: false,
        topology: [0; 6],
        ext_topology: [0; 4],
    };
    let env = msr::Env {
        feature_control: 0x5,
        arch_capabilities: 0,
        core_capabilities: None,
        misc_enable: 0x85_1889,
        apic_base: 0xfee0_0d00,
        xss: Some(0x1800),
    };
    let io = io::Config {
        console: Some(0x3f8),
        pm1a: Some(Pm1 {
            port: 0x604,
            len: 2,
        }),
        pm1b: None,
        s5: Some((0, 0)),
        smi: None,
        hidden: &[],
    };
    let mut discovery = [Regs {
        eax: 0,
        ebx: 0,
        ecx: 0,
        edx: 0,
    }; 7];
    discovery[0] = Regs {
        eax: 0x4000_0005,
        ebx: 0x766e_614e,
        ecx: 0x6820_7869,
        edx: 0x76,
    };
    Policy {
        cpuid: config,
        msr: env,
        msr_config: msr::Config {
            spec_ctrl: true,
            forward_tpr: false,
            vendor: msr::Vendor::Intel,
            debugctl: 0x3,
        },
        io,
        xcr0: 0x2e7,
        discovery,
        halt_state: true,
    }
}

fn run(block: &mut Block, exit: Exit, len: u8, cpu: &mut Cpu) -> Next {
    run_with(block, exit, len, &policy(), cpu)
}

fn run_with(block: &mut Block, exit: Exit, len: u8, policy: &Policy, cpu: &mut Cpu) -> Next {
    let info = ExitInfo {
        exit,
        insn_len: len,
        interrupted: None,
        reason: 0,
    };
    handle(block, info, policy, cpu).0
}

#[test]
fn cpuid_completes_with_the_view() {
    let mut block = root();
    block.set_reg(Reg::Gpr(0), 0xdead_beef_0000_0001);
    let mut cpu = Cpu::default();
    assert_eq!(run(&mut block, Exit::Cpuid, 2, &mut cpu), ENTER);
    // Leaf 1 without VMX, SMX, the debug store, and the hypervisor bit; OSXSAVE from CR4.
    assert_eq!(block.reg(Reg::Gpr(0)), 0xffff_ffff);
    assert_eq!(block.reg(Reg::Gpr(1)), 0x7ffb_f78b);
    assert_eq!(block.reg(Reg::Gpr(2)), 0xffdf_ffff);
    assert_eq!(block.reg(Reg::Rip), RIP + 2);
    assert_eq!(block.blocking, (false, false));
}

#[test]
fn cpuid_answers_hvs_discovery_leaves() {
    let mut block = root();
    block.set_reg(Reg::Gpr(0), 0x4000_0000);
    let mut cpu = Cpu::default();
    assert_eq!(run(&mut block, Exit::Cpuid, 2, &mut cpu), ENTER);
    assert_eq!(block.reg(Reg::Gpr(3)), 0x766e_614e);
    assert!(cpu.log.is_empty());
    // The fast-path leaf comes from the table too, without a CPUID: the CPU would answer all ones
    // here, and the root's view of it zeros.
    let mut policy = policy();
    policy.discovery[6].eax = 0x7;
    let mut block = root();
    block.set_reg(Reg::Gpr(0), 0x4000_0006);
    assert_eq!(
        run_with(&mut block, Exit::Cpuid, 2, &policy, &mut cpu),
        ENTER
    );
    let answer = [0, 3, 1, 2].map(|n| block.reg(Reg::Gpr(n)));
    assert_eq!(answer, [0x7, 0, 0, 0]);
    assert!(cpu.log.is_empty());
}

#[test]
fn rip_wraps_at_32_bits_outside_64_bit_mode() {
    let mut block = root();
    block.set_reg(Reg::Efer, 0);
    block.set_reg(Reg::Rip, 0xffff_fffe);
    let mut cpu = Cpu::default();
    assert_eq!(run(&mut block, Exit::Cpuid, 2, &mut cpu), ENTER);
    assert_eq!(block.reg(Reg::Rip), 0);
}

#[test]
fn msrs() {
    let mut cpu = Cpu::default();
    // RDMSR of IA32_FEATURE_CONTROL: locked, without VMX.
    let mut block = root();
    block.set_reg(Reg::Gpr(1), 0x3a);
    assert_eq!(run(&mut block, msr_exit(0x3a, false), 2, &mut cpu), ENTER);
    assert_eq!((block.reg(Reg::Gpr(0)), block.reg(Reg::Gpr(2))), (1, 0));
    // WRMSR of IA32_DEBUGCTL: LBR and BTF go to the guest's register, other bits raise #GP.
    let mut block = root();
    block.set_reg(Reg::Gpr(0), 3);
    assert_eq!(run(&mut block, msr_exit(0x1d9, true), 2, &mut cpu), ENTER);
    assert_eq!(block.reg(Reg::DebugCtl), 3);
    let mut block = root();
    block.set_reg(Reg::Gpr(0), 4);
    assert_eq!(run(&mut block, msr_exit(0x1d9, true), 2, &mut cpu), GP);
    assert_eq!(block.reg(Reg::Rip), RIP);
    // A write that hv makes for the root raises the CPU's #GP in the root.
    let mut block = root();
    block.set_reg(Reg::Gpr(0), 0x800);
    cpu.refuse_msrs = true;
    assert_eq!(run(&mut block, msr_exit(0xda0, true), 2, &mut cpu), GP);
    cpu.refuse_msrs = false;
    assert_eq!(run(&mut block, msr_exit(0xda0, true), 2, &mut cpu), ENTER);
    // The MTRRs and the ICR go to the caller, which completes them.
    let mut block = root();
    block.set_reg(Reg::Gpr(2), 0x1);
    block.set_reg(Reg::Gpr(0), 0x4500);
    assert_eq!(
        run(&mut block, msr_exit(0x830, true), 2, &mut cpu),
        Next::Icr(0x1_0000_4500)
    );
    assert_eq!(
        run(&mut block, msr_exit(0x2ff, false), 2, &mut cpu),
        Next::Mtrr {
            msr: 0x2ff,
            value: None
        }
    );
    assert_eq!(block.reg(Reg::Rip), RIP);
    // A native MSR doesn't exit, and an unlisted one raises #GP.
    assert_eq!(
        run(&mut block, msr_exit(0x10, false), 2, &mut cpu),
        Next::Other
    );
    assert_eq!(run(&mut block, msr_exit(0x480, false), 2, &mut cpu), GP);
}

#[test]
fn the_roots_ia32_spec_ctrl_raises_gp_where_hv_doesnt_switch_it() {
    let mut cpu = Cpu::default();
    let unswitched = Policy {
        msr_config: msr::Config {
            spec_ctrl: false,
            ..policy().msr_config
        },
        ..policy()
    };
    for write in [false, true] {
        let mut block = root();
        block.set_reg(Reg::Gpr(1), 0x48);
        block.set_reg(Reg::Gpr(0), 0x1);
        let info = ExitInfo {
            exit: msr_exit(0x48, write),
            insn_len: 2,
            interrupted: None,
            reason: 0,
        };
        assert_eq!(
            handle(&mut block, info, &unswitched, &mut cpu).0,
            GP,
            "write {write}"
        );
        assert_eq!(
            block.reg(Reg::Rip),
            RIP,
            "a fault doesn't complete the access"
        );
        assert_eq!(
            run(&mut block, msr_exit(0x48, write), 2, &mut cpu),
            Next::Other,
            "where hv switches it, the register is native"
        );
        assert_eq!(
            handle(
                &mut block,
                ExitInfo {
                    exit: msr_exit(0x49, true),
                    ..info
                },
                &unswitched,
                &mut cpu
            )
            .0,
            Next::Other,
            "IA32_PRED_CMD stays native"
        );
    }
}

#[test]
fn amd_msrs_that_hv_forwards() {
    let mut policy = policy();
    policy.msr_config.vendor = msr::Vendor::Amd;
    let mut cpu = Cpu::default();
    // RDMSR of HWCR: hv reads it on the CPU, and the root gets the value in EDX:EAX.
    let mut block = root();
    let hwcr = msr_exit(0xc001_0015, false);
    assert_eq!(run_with(&mut block, hwcr, 2, &policy, &mut cpu), ENTER);
    assert_eq!(
        (block.reg(Reg::Gpr(0)), block.reg(Reg::Gpr(2))),
        (0x89ab_cdef, 0x0123_4567)
    );
    assert_eq!(block.reg(Reg::Rip), RIP + 2);
    // HWCR's writes complete without reaching the CPU.
    block.set_reg(Reg::Gpr(0), 1 << 30);
    let write = msr_exit(0xc001_0015, true);
    assert_eq!(run_with(&mut block, write, 2, &policy, &mut cpu), ENTER);
    assert_eq!(cpu.log, ["rdmsr"]);
    // A read that the CPU refuses raises #GP in the root.
    cpu.refuse_msrs = true;
    let mut block = root();
    assert_eq!(run_with(&mut block, hwcr, 2, &policy, &mut cpu), GP);
    assert_eq!(block.reg(Reg::Rip), RIP);
}

fn msr_exit(msr: u32, write: bool) -> Exit {
    Exit::Msr { msr, write }
}

fn io_exit(port: u16, size: u8, write: bool, string: bool) -> Exit {
    Exit::PortIo {
        port,
        size,
        write,
        string,
        rep: false,
    }
}

#[test]
fn port_io() {
    let mut cpu = Cpu {
        input: 0x1234_5678,
        ..Cpu::default()
    };
    // COM1 reads as all ones in AL, and the rest of RAX stays.
    let mut block = root();
    block.set_reg(Reg::Gpr(0), 0xaaaa_aaaa_aaaa_aa00);
    assert_eq!(
        run(&mut block, io_exit(0x3f8, 1, false, false), 1, &mut cpu),
        ENTER
    );
    assert_eq!(block.reg(Reg::Gpr(0)), 0xaaaa_aaaa_aaaa_aaff);
    // A sleep request other than S5 is dropped; a write without SLP_EN goes to the hardware.
    let mut block = root();
    block.set_reg(Reg::Gpr(0), 0x3400);
    assert_eq!(
        run(&mut block, io_exit(0x604, 2, true, false), 1, &mut cpu),
        ENTER
    );
    assert!(cpu.out.is_empty());
    block.set_reg(Reg::Gpr(0), 0x1400);
    assert_eq!(
        run(&mut block, io_exit(0x604, 2, true, false), 1, &mut cpu),
        ENTER
    );
    assert_eq!(cpu.out, [(0x604, 2, 0x1400)]);
    // A 32-bit IN that hv forwards zero-extends into RAX.
    let mut block = root();
    block.set_reg(Reg::Gpr(0), !0);
    assert_eq!(
        run(&mut block, io_exit(0x604, 4, false, false), 1, &mut cpu),
        ENTER
    );
    assert_eq!(block.reg(Reg::Gpr(0)), 0x1234_5678);
    // String I/O to a port that hv owns raises #GP.
    assert_eq!(
        run(&mut block, io_exit(0x3f8, 1, true, true), 1, &mut cpu),
        GP
    );
    // To any other port, it goes to the caller, and hv makes no access.
    assert_eq!(
        run(&mut block, io_exit(0x80, 1, true, true), 1, &mut cpu),
        Next::Other
    );
    assert_eq!(cpu.out, [(0x604, 2, 0x1400)]);
}

#[test]
fn config_ports_go_to_the_lock() {
    let mut cpu = Cpu {
        input: 0x1234_5678,
        ..Cpu::default()
    };
    let mut policy = policy();
    policy.io.hidden = &[0x0002];
    // A dword OUT to CONFIG_ADDRESS goes to hv's configuration lock, which completes it.
    let mut block = root();
    block.set_reg(Reg::Gpr(0), 0xaaaa_aaaa_8000_0200);
    assert_eq!(
        run_with(
            &mut block,
            io_exit(0xcf8, 4, true, false),
            1,
            &policy,
            &mut cpu
        ),
        ENTER
    );
    assert_eq!(block.reg(Reg::Rip), RIP + 1);
    // A word IN from CONFIG_DATA's upper half gets the lock's value in AX, and the rest of RAX
    // stays.
    assert_eq!(
        run_with(
            &mut block,
            io_exit(0xcfe, 2, false, false),
            2,
            &policy,
            &mut cpu
        ),
        ENTER
    );
    assert_eq!(block.reg(Reg::Gpr(0)), 0xaaaa_aaaa_8000_5678);
    assert_eq!(block.reg(Reg::Rip), RIP + 3);
    // A byte OUT to CONFIG_DATA hands the lock AL alone, and RAX stays.
    assert_eq!(
        run_with(
            &mut block,
            io_exit(0xcfd, 1, true, false),
            1,
            &policy,
            &mut cpu
        ),
        ENTER
    );
    assert_eq!(block.reg(Reg::Gpr(0)), 0xaaaa_aaaa_8000_5678);
    assert_eq!(block.reg(Reg::Rip), RIP + 4);
    assert_eq!(
        cpu.config,
        [
            (0xcf8, 4, Some(0x8000_0200)),
            (0xcfe, 2, None),
            (0xcfd, 1, Some(0x78))
        ]
    );
    assert!(cpu.out.is_empty());
}

/// The firmware's SMI handler finds the root's registers at an access to the SMI command port, and
/// the root gets what it leaves in them, but in RSP.
#[test]
fn smi_commands_carry_the_roots_registers() {
    let gpr: [u64; 16] = array::from_fn(|i| 0x5a5a_0000_0000_00f0 | (i as u64) << 32);
    let answer: [u64; 16] = array::from_fn(|i| 0xa5a5_0000_1234_5678 | (i as u64) << 32);
    let mut cpu = Cpu::default();
    let mut policy = policy();
    policy.io.smi = Some(io::Smi {
        port: 0xb2,
        s4bios: 0xf2,
    });
    let mut access = |write, rflags, carry| {
        let mut block = root();
        for (n, value) in (0..).zip(gpr) {
            block.set_reg(Reg::Gpr(n), value);
        }
        block.set_reg(Reg::Rflags, rflags);
        cpu.answer = Some(SmiRegs { gpr: answer, carry });
        let exit = io_exit(0xb2, 1, write, false);
        assert_eq!(run_with(&mut block, exit, 2, &policy, &mut cpu), ENTER);
        let after: [u64; 16] = array::from_fn(|i| block.reg(Reg::Gpr(i as u8)));
        (after, block.reg(Reg::Rflags), block.reg(Reg::Rip))
    };
    let mut left = answer;
    left[4] = gpr[4];
    // An OUT with CF set, whose handler clears it, and an IN with CF clear, whose handler sets it.
    assert_eq!(access(true, 0x247, false), (left, 0x246, RIP + 2));
    assert_eq!(access(false, 0x246, true), (left, 0x247, RIP + 2));
    let found = |write, carry| (0xb2, 1, write, SmiRegs { gpr, carry });
    assert_eq!(cpu.smi, [found(true, true), found(false, false)]);
    // hv drops the S4BIOS request.
    let mut block = root();
    block.set_reg(Reg::Gpr(0), 0xf2);
    let request = io_exit(0xb2, 1, true, false);
    assert_eq!(run_with(&mut block, request, 2, &policy, &mut cpu), ENTER);
    assert_eq!(block.reg(Reg::Gpr(0)), 0xf2);
    assert_eq!(cpu.smi.len(), 2);
    assert!(cpu.out.is_empty() && cpu.config.is_empty());
}

#[test]
fn xsetbv_and_cr4() {
    let mut cpu = Cpu::default();
    let mut block = root();
    block.set_reg(Reg::Gpr(0), 0x7);
    assert_eq!(run(&mut block, Exit::Xsetbv, 3, &mut cpu), ENTER);
    assert_eq!(cpu.xcr0, Some(0x7));
    let mut block = root();
    block.set_reg(Reg::Gpr(0), 0x1f);
    assert_eq!(run(&mut block, Exit::Xsetbv, 3, &mut cpu), GP);
    let write = Exit::CrAccess {
        cr: 4,
        op: CrOp::Write { gpr: 0 },
    };
    assert_eq!(run(&mut block, write, 3, &mut cpu), GP);
    let read = Exit::CrAccess {
        cr: 3,
        op: CrOp::Read { gpr: 0 },
    };
    assert_eq!(run(&mut block, read, 3, &mut cpu), Next::Reset);
}

#[test]
fn gp_in_real_mode_has_no_error_code() {
    let gp = Next::Enter {
        raise: Some(Injection::Exception {
            vector: 13,
            error_code: None,
        }),
    };
    let mut cpu = Cpu::default();
    // A root AP's vCPU after its SIPI: CR0.PE clear, so VM entry refuses an error code.
    let mut block = root();
    block.set_reg(Reg::Cr0, 0x6000_0010);
    block.set_reg(Reg::Efer, 0);
    block.set_reg(Reg::Attributes(Segment::Cs), 0x9b);
    assert_eq!(run(&mut block, msr_exit(0x480, false), 2, &mut cpu), gp);
    assert_eq!(
        run(&mut block, io_exit(0x3f8, 1, true, true), 1, &mut cpu),
        gp
    );
    block.set_reg(Reg::Gpr(0), 0x1f);
    assert_eq!(run(&mut block, Exit::Xsetbv, 3, &mut cpu), gp);
    assert_eq!(block.reg(Reg::Rip), RIP);
}

#[test]
fn faults_push_rf() {
    let mut cpu = Cpu::default();
    // #GP for an unlisted MSR, and #UD for a VMX instruction: RIP stays at the instruction, and
    // RFLAGS.RF goes into the image that the fault pushes.
    for (exit, fault) in [(msr_exit(0x480, false), GP), (Exit::VirtInstruction, UD)] {
        let mut block = root();
        assert_eq!(run(&mut block, exit, 3, &mut cpu), fault, "{exit:?}");
        assert_eq!(block.reg(Reg::Rip), RIP);
        assert_eq!(block.reg(Reg::Rflags), 0x1_0246);
    }
}

#[test]
fn instructions() {
    let mut cpu = Cpu::default();
    let mut block = root();
    for exit in [
        Exit::Getsec,
        Exit::VirtInstruction,
        Exit::Monitor,
        Exit::Mwait,
    ] {
        assert_eq!(run(&mut block, exit, 3, &mut cpu), UD, "{exit:?}");
    }
    assert_eq!(block.reg(Reg::Rip), RIP);
    assert_eq!(run(&mut block, Exit::Invd, 2, &mut cpu), ENTER);
    assert_eq!(cpu.log, ["wbinvd"]);
    assert_eq!(run(&mut block, Exit::Hlt, 1, &mut cpu), ENTER);
    assert_eq!(block.activity, Activity::Halted);
    assert_eq!(block.reg(Reg::Rip), RIP + 3);
    assert_eq!(run(&mut block, Exit::TripleFault, 0, &mut cpu), Next::Reset);
    assert_eq!(
        run(&mut block, Exit::Hypercall, 3, &mut cpu),
        Next::Hypercall
    );
    assert_eq!(run(&mut block, Exit::Nmi, 0, &mut cpu), Next::Other);
}

/// An AP's vCPU after the root's SIPI: real mode at 9D00:0000, with INIT's CR0 (CD, NW, ET, and
/// NE, which VMX operation fixes), a 32-bit busy TSS, and RAX holding `rax`.
fn real_mode(rax: u64) -> Block {
    let mut block = Block {
        regs: Vec::new(),
        activity: Activity::Active,
        blocking: (false, false),
        cr0_owned: Owned {
            mask: CR0_OWNED,
            shadow: 0x2000_0020,
        },
    };
    for (r, v) in [
        (Reg::Rip, 0x20),
        (Reg::Cr0, 0x6000_0030),
        (Reg::Attributes(Segment::Cs), 0x93),
        (Reg::Attributes(Segment::Tr), 0x8b),
        (Reg::Gpr(0), rax),
    ] {
        block.set_reg(r, v);
    }
    block
}

fn mov_to_cr0(gpr: u8) -> Exit {
    Exit::CrAccess {
        cr: 0,
        op: CrOp::Write { gpr },
    }
}

#[test]
fn cr0_writes_switch_an_ap_from_real_mode_to_long_mode() {
    let mut cpu = Cpu::default();
    // The trampoline clears CD and NW and sets PE, from real mode.
    let mut block = real_mode(0x31);
    assert_eq!(run(&mut block, mov_to_cr0(0), 3, &mut cpu), ENTER);
    assert_eq!(block.reg(Reg::Cr0), 0x31);
    assert_eq!(block.reg(Reg::Rip), 0x23);
    // In 32-bit code, with CR4.PAE and IA32_EFER.LME set, it sets PG: IA-32e mode is active, and
    // hv flushes the VP's translations.
    block.set_reg(Reg::Attributes(Segment::Cs), 0xc09b);
    block.set_reg(Reg::Cr4, 0x20);
    block.set_reg(Reg::Efer, 0x100);
    block.set_reg(Reg::Gpr(1), 0xffff_ffff_8000_0031);
    assert_eq!(run(&mut block, mov_to_cr0(1), 3, &mut cpu), Next::Flush);
    assert_eq!(block.reg(Reg::Cr0), 0x8000_0031);
    assert_eq!(block.reg(Reg::Efer), 0x500);
    assert_eq!(block.reg(Reg::Rip), 0x26);
}

#[test]
fn cr0_writes_keep_nw_in_the_read_shadow_only() {
    let mut cpu = Cpu::default();
    // From the INIT state, whose NW the root reads from the shadow, a write that keeps CD and NW
    // and sets PE: the root reads them back, and the CPU runs with NW clear.
    let mut block = real_mode(0x6000_0031);
    assert_eq!(run(&mut block, mov_to_cr0(0), 3, &mut cpu), ENTER);
    assert_eq!(block.reg(Reg::Cr0), 0x4000_0031);
    assert_eq!(block.cr0_owned.shadow, 0x2000_0021);
    assert_eq!(block.cr0_owned.visible(block.reg(Reg::Cr0)), 0x6000_0031);
    // Clearing them and PE again: NW leaves the shadow, and NE stays.
    block.set_reg(Reg::Gpr(0), 0x30);
    assert_eq!(run(&mut block, mov_to_cr0(0), 3, &mut cpu), ENTER);
    assert_eq!(block.reg(Reg::Cr0), 0x30);
    assert_eq!(block.cr0_owned.shadow, 0x20);
}

#[test]
fn cr0_writes_fault_as_on_the_processor() {
    // In real mode, with CR0.PE clear, the #GP has no error code (`gp_injection`).
    let real_gp = Next::Enter {
        raise: Some(Injection::Exception {
            vector: 13,
            error_code: None,
        }),
    };
    let mut cpu = Cpu::default();
    for (rax, why) in [
        (0x8000_0030, "PG without PE"),
        (0x2000_0031, "NW without CD"),
        (0x11, "NE clear"),
    ] {
        let mut block = real_mode(rax);
        assert_eq!(
            run(&mut block, mov_to_cr0(0), 3, &mut cpu),
            real_gp,
            "{why}"
        );
        assert_eq!(block.reg(Reg::Rip), 0x20, "{why}");
    }
    // Activating IA-32e mode without CR4.PAE.
    let mut block = real_mode(0x8000_0031);
    block.set_reg(Reg::Cr0, 0x31);
    block.set_reg(Reg::Efer, 0x100);
    assert_eq!(run(&mut block, mov_to_cr0(0), 3, &mut cpu), GP);
    // Clearing PG in 64-bit mode.
    let mut block = root();
    block.set_reg(Reg::Cr0, 0x8005_0033);
    block.set_reg(Reg::Gpr(0), 0x33);
    assert_eq!(run(&mut block, mov_to_cr0(0), 3, &mut cpu), GP);
}

#[test]
fn cr0_writes_leave_64_bit_mode_and_refuse_pae_paging() {
    let mut cpu = Cpu::default();
    // From compatibility mode, clearing PG deactivates IA-32e mode.
    let mut block = real_mode(0x31);
    block.set_reg(Reg::Cr0, 0x8000_0031);
    block.set_reg(Reg::Cr4, 0x20);
    block.set_reg(Reg::Efer, 0x500);
    block.set_reg(Reg::Attributes(Segment::Cs), 0xc09b);
    assert_eq!(run(&mut block, mov_to_cr0(0), 3, &mut cpu), Next::Flush);
    assert_eq!(block.reg(Reg::Cr0), 0x31);
    assert_eq!(block.reg(Reg::Efer), 0x100);
    // PAE paging, PG with CR4.PAE and without IA32_EFER.LME, isn't a mode that hv runs the root
    // in.
    let mut block = real_mode(0x8000_0031);
    block.set_reg(Reg::Cr0, 0x31);
    block.set_reg(Reg::Cr4, 0x20);
    assert_eq!(run(&mut block, mov_to_cr0(0), 3, &mut cpu), Next::Reset);
    assert_eq!(block.reg(Reg::Cr0), 0x31);
    // Nor does hv keep the root there once a native MOV to CR4 has set PAE under 32-bit paging: a
    // write that keeps PG, here setting CD and NW, resets too.
    let mut block = real_mode(0xe000_0031);
    block.set_reg(Reg::Cr0, 0x8000_0031);
    block.set_reg(Reg::Cr4, 0x20);
    assert_eq!(run(&mut block, mov_to_cr0(0), 3, &mut cpu), Next::Reset);
    assert_eq!(block.reg(Reg::Cr0), 0x8000_0031);
}

#[test]
fn lmsw_sets_pe_but_never_clears_it() {
    let mut cpu = Cpu::default();
    let mut block = real_mode(0);
    let lmsw = |source| Exit::CrAccess {
        cr: 0,
        op: CrOp::Lmsw { source },
    };
    assert_eq!(run(&mut block, lmsw(0xb), 3, &mut cpu), ENTER);
    assert_eq!(block.reg(Reg::Cr0), 0x6000_003b);
    assert_eq!(run(&mut block, lmsw(0x4), 3, &mut cpu), ENTER);
    assert_eq!(block.reg(Reg::Cr0), 0x6000_0035);
}

#[test]
fn a_completed_instruction_raises_the_single_step_trap_unless_btf_is_set() {
    let mut cpu = Cpu::default();
    // RFLAGS.TF, with B1 still pending from a MOV SS before the CPUID.
    let mut block = root();
    block.set_reg(Reg::Rflags, 0x346);
    block.set_reg(Reg::PendingDebug, 0x2);
    assert_eq!(run(&mut block, Exit::Cpuid, 2, &mut cpu), ENTER);
    assert_eq!(block.reg(Reg::PendingDebug), 0x12);
    // A HLT halts with the trap pending, as VM entry in the HLT state needs it.
    let mut block = root();
    block.set_reg(Reg::Rflags, 0x346);
    assert_eq!(run(&mut block, Exit::Hlt, 1, &mut cpu), ENTER);
    assert_eq!(
        (block.activity, block.reg(Reg::PendingDebug)),
        (Activity::Halted, 0x10)
    );
    // The caller completes an ICR write the same way.
    let mut block = root();
    block.set_reg(Reg::Rflags, 0x346);
    block.set_reg(Reg::Gpr(0), 0x4500);
    assert_eq!(
        run(&mut block, msr_exit(0x830, true), 2, &mut cpu),
        Next::Icr(0x4500)
    );
    assert_eq!(block.reg(Reg::PendingDebug), 0);
    complete(&mut block, 2);
    assert_eq!(block.reg(Reg::PendingDebug), 0x10);
    // IA32_DEBUGCTL.BTF keeps single steps for branches: neither the CPUID nor the HLT raises one,
    // and VM entry in the HLT state needs none pending.
    let mut block = root();
    block.set_reg(Reg::Rflags, 0x346);
    block.set_reg(Reg::DebugCtl, 0x2);
    assert_eq!(run(&mut block, Exit::Cpuid, 2, &mut cpu), ENTER);
    assert_eq!(block.reg(Reg::PendingDebug), 0);
    assert_eq!(run(&mut block, Exit::Hlt, 1, &mut cpu), ENTER);
    assert_eq!(
        (block.activity, block.reg(Reg::PendingDebug)),
        (Activity::Halted, 0)
    );
    // Without RFLAGS.TF, nothing is pending.
    let mut block = root();
    assert_eq!(run(&mut block, Exit::Cpuid, 2, &mut cpu), ENTER);
    assert_eq!(block.reg(Reg::PendingDebug), 0);
}

/// The root's WRMSR of `value` to IA32_DEBUGCTL, which holds `old`, under RFLAGS.TF, by Intel's
/// table and by AMD's, which VMX and SVM run the root with: IA32_DEBUGCTL and the pending debug
/// exceptions after it.
fn debugctl_write_under_tf(old: u64, value: u64) -> [(u64, u64); 2] {
    [msr::Vendor::Intel, msr::Vendor::Amd].map(|vendor| {
        let mut policy = policy();
        policy.msr_config.vendor = vendor;
        let mut block = root();
        block.set_reg(Reg::Rflags, 0x346);
        block.set_reg(Reg::DebugCtl, old);
        block.set_reg(Reg::Gpr(0), value);
        let exit = msr_exit(0x1d9, true);
        let next = run_with(&mut block, exit, 2, &policy, &mut Cpu::default());
        assert_eq!(next, ENTER, "{vendor:?}");
        (block.reg(Reg::DebugCtl), block.reg(Reg::PendingDebug))
    })
}

#[test]
fn a_debugctl_write_that_sets_btf_still_raises_the_single_step_trap() {
    // The WRMSR retires with BTF as it was, clear, so it traps; BTF holds from the next
    // instruction on.
    assert_eq!(debugctl_write_under_tf(0, 0x2), [(0x2, 0x10); 2]);
}

#[test]
fn a_debugctl_write_that_clears_btf_raises_no_single_step_trap() {
    // The WRMSR retires with BTF as it was, set, which keeps single steps for branches.
    assert_eq!(debugctl_write_under_tf(0x2, 0), [(0, 0); 2]);
}

#[test]
fn a_completed_instruction_clears_rf() {
    // `complete` clears RF whatever the exit saved: an EPT violation outside event delivery saves
    // RF set (SDM Vol. 3C §28.3.3), and an instruction that hv emulates after one mustn't suppress
    // the next instruction's breakpoint.
    let mut cpu = Cpu::default();
    let mut block = root();
    block.set_reg(Reg::Rflags, 0x1_0246);
    assert_eq!(run(&mut block, Exit::Cpuid, 2, &mut cpu), ENTER);
    assert_eq!(block.reg(Reg::Rflags), 0x246);
}

#[test]
fn hlt_leaves_the_vp_active_without_the_halt_state() {
    // Where the backend doesn't enter a vCPU in the HLT activity state, as under nested VMX on
    // WHPX, the root's HLT completes, and its vCPU stays active, past it, for the next entry.
    let mut block = root();
    let mut cpu = Cpu::default();
    let policy = Policy {
        halt_state: false,
        ..policy()
    };
    let info = ExitInfo {
        exit: Exit::Hlt,
        insn_len: 1,
        interrupted: None,
        reason: 0,
    };
    assert_eq!(handle(&mut block, info, &policy, &mut cpu).0, ENTER);
    assert_eq!(block.activity, Activity::Active);
    assert_eq!(block.reg(Reg::Rip), RIP + 1);
}
