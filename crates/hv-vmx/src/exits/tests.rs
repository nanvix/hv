// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use hv_virt::block::ControlBlock;
use hv_virt::guest::{Owned, Reg};

use super::*;
use crate::caps::discover;
use crate::filter::{Bitmaps, Filter};
use crate::fixtures::{ICR_ONLY, NESTED, host, region};

/// A block under nested VMX whose filter intercepts COM1's data port and, of the covered MSRs,
/// only writes of the x2APIC ICR.
fn block() -> Block {
    let caps = discover(&NESTED).unwrap();
    let mut bitmaps = Box::new(Bitmaps {
        io: [0; 1024],
        msr: ICR_ONLY,
    });
    bitmaps.io[0x3f8 / 64] = 1 << (0x3f8 % 64);
    let bitmaps: &'static Bitmaps = Box::leak(bitmaps);
    // SAFETY: the test never hands the filter or the block to a processor.
    let filter = unsafe { Filter::new(bitmaps, 0x30_0000) };
    Block::new(&caps, host(), region(0x40_0000), &filter, false)
}

/// An exit for `reason` with qualification `qualification` and an instruction 2 bytes long.
fn raw(reason: u32, qualification: u64) -> run::Exit {
    run::Exit {
        reason,
        qualification,
        instruction_length: 2,
        interruption_info: 0,
        interruption_error_code: 0,
        idt_vectoring_info: 0,
        idt_vectoring_error_code: 0,
        guest_physical: 0,
        guest_linear: 0,
    }
}

#[test]
fn instruction_exits_carry_their_length() {
    let info = decode(&raw(10, 0), &block());
    assert_eq!(
        (info.exit, info.insn_len, info.interrupted, info.reason),
        (Exit::Cpuid, 2, None, 10)
    );
    assert_eq!(decode(&raw(18, 0), &block()).exit, Exit::Hypercall);
}

#[test]
fn hv_acts_on_an_nmis_and_a_machine_checks_exit_even_if_it_gives_them_up() {
    let acted_on = |reason, interruption_info| {
        acted_on(&run::Exit {
            interruption_info,
            ..raw(reason, 0)
        })
    };
    assert_eq!(acted_on(0, 0x8000_0202), Some(GivenUp::Nmi));
    assert_eq!(acted_on(0, 0x8000_0312), Some(GivenUp::MachineCheck));
    // Without the valid bit, another exception, and INT 18.
    assert_eq!(acted_on(0, 0x202), None);
    assert_eq!(acted_on(0, 0x8000_030e), None);
    assert_eq!(acted_on(0, 0x8000_0412), None);
    // Another exit's reason, and an entry that a machine check failed, which is always reported.
    assert_eq!(acted_on(1, 0x8000_0202), None);
    assert_eq!(acted_on(0x8000_0029, 0x8000_0312), None);
}

#[test]
fn exits_that_the_controls_dont_enable_are_unsupported() {
    let mut block = block();
    // Nested VMX forces HLT exiting on.
    assert_eq!(decode(&raw(12, 0), &block).exit, Exit::Hlt);
    block.vmcs.checked.controls.proc1 &= !0x80;
    let unsupported = Exit::Unsupported { reason: 12 };
    assert_eq!(decode(&raw(12, 0), &block).exit, unsupported);
    // RDPMC exits only once RDPMC exiting (primary bit 11) is on.
    assert_eq!(
        decode(&raw(15, 0), &block).exit,
        Exit::Unsupported { reason: 15 }
    );
    block.vmcs.checked.controls.proc1 |= 0x800;
    assert_eq!(decode(&raw(15, 0), &block).exit, Exit::Rdpmc);
    // ENCLS exits only once ENCLS exiting (secondary bit 15) is on, which nested VMX doesn't
    // allow, and hv refuses it as it does the VMX instructions.
    assert_eq!(
        decode(&raw(60, 0), &block).exit,
        Exit::Unsupported { reason: 60 }
    );
    block.vmcs.checked.controls.proc2 |= 0x8000;
    assert_eq!(decode(&raw(60, 0), &block).exit, Exit::VirtInstruction);
    // The VMX-preemption timer expires only once its control (pin-based bit 6) is on, and only for
    // a guest that asked for a timer.
    block.timer = Some(1);
    assert_eq!(
        decode(&raw(52, 0), &block).exit,
        Exit::Unsupported { reason: 52 }
    );
    block.vmcs.checked.controls.pin |= 0x40;
    assert_eq!(decode(&raw(52, 0), &block).exit, Exit::TimerExpired);
    block.timer = None;
    assert_eq!(
        decode(&raw(52, 0), &block).exit,
        Exit::Unsupported { reason: 52 }
    );
    // A failed entry is never an exit of the guest's.
    let failed = Exit::Unsupported {
        reason: 0x8000_0021,
    };
    assert_eq!(decode(&raw(0x8000_0021, 0), &block).exit, failed);
}

#[test]
fn exceptions_exit_by_the_exception_bitmap() {
    let mut block = block();
    // A #PF at 0xdead_b000 for a write to a present page, whose address the exit leaves in the
    // qualification rather than in CR2.
    let mut page_fault = raw(0, 0xdead_b000);
    page_fault.interruption_info = 0x8000_0b0e;
    page_fault.interruption_error_code = 3;
    let unsupported = Exit::Unsupported { reason: 0 };
    assert_eq!(decode(&page_fault, &block).exit, unsupported);
    block.vmcs.unchecked.exception_bitmap = (1 << 1) | (1 << 3) | (1 << 14);
    let exit = Exit::Exception {
        vector: 14,
        error_code: Some(3),
        payload: 0xdead_b000,
        software: false,
    };
    assert_eq!(decode(&page_fault, &block).exit, exit);
    let mut nmi = raw(0, 0);
    nmi.interruption_info = 0x8000_0202;
    // hv's VMCSs always set NMI exiting.
    assert_eq!(decode(&nmi, &block).exit, Exit::Nmi);
}

#[test]
fn a_machine_check_is_its_own_exit() {
    let mut block = block();
    // A #MC, a hardware exception with vector 18, exits only where the bitmap has it, as every
    // child's does.
    let mut machine_check = raw(0, 0);
    machine_check.interruption_info = 0x8000_0312;
    let unsupported = Exit::Unsupported { reason: 0 };
    assert_eq!(decode(&machine_check, &block).exit, unsupported);
    block.vmcs.unchecked.exception_bitmap = 1 << 18;
    let info = decode(&machine_check, &block);
    assert_eq!(
        (info.exit, info.reason),
        (Exit::MachineCheck { entry: false }, 0)
    );
}

#[test]
fn a_debug_exception_carries_its_conditions_and_int3_none() {
    let mut block = block();
    block.vmcs.unchecked.exception_bitmap = (1 << 1) | (1 << 3) | (1 << 14);
    // A single step (BS) and breakpoint 0 (B0); the decoder drops what isn't a debug condition.
    let mut debug = raw(0, 0x1_0000_4001);
    debug.interruption_info = 0x8000_0301;
    let exit = Exit::Exception {
        vector: 1,
        error_code: None,
        payload: 0x4001,
        software: false,
    };
    assert_eq!(decode(&debug, &block).exit, exit);
    // INT3, a software exception (type 6), exits on the instruction, which is 1 byte long.
    let mut int3 = raw(0, 0);
    int3.interruption_info = 0x8000_0603;
    int3.instruction_length = 1;
    let info = decode(&int3, &block);
    let exit = Exit::Exception {
        vector: 3,
        error_code: None,
        payload: 0,
        software: true,
    };
    assert_eq!((info.exit, info.insn_len), (exit, 1));
    // No software exception has vector 14.
    let mut bogus = raw(0, 0);
    bogus.interruption_info = 0x8000_060e;
    assert_eq!(decode(&bogus, &block).exit, Exit::Unsupported { reason: 0 });
}

#[test]
fn port_io_and_msrs_exit_by_the_filter() {
    let mut block = block();
    // OUT DX, AL to COM1's data port, then to its next port.
    let com1 = Exit::PortIo {
        port: 0x3f8,
        size: 1,
        write: true,
        string: false,
        rep: false,
    };
    assert_eq!(decode(&raw(30, 0x3f8 << 16), &block).exit, com1);
    let unsupported = Exit::Unsupported { reason: 30 };
    assert_eq!(decode(&raw(30, 0x3f9 << 16), &block).exit, unsupported);
    // RDMSR of a covered MSR that the filter doesn't intercept, then of an uncovered one.
    block.set_reg(Reg::Gpr(1), 0x10);
    let unsupported = Exit::Unsupported { reason: 31 };
    assert_eq!(decode(&raw(31, 0), &block).exit, unsupported);
    block.set_reg(Reg::Gpr(1), 0x4000_0000);
    let msr = Exit::Msr {
        msr: 0x4000_0000,
        write: false,
    };
    assert_eq!(decode(&raw(31, 0), &block).exit, msr);
}

#[test]
fn cr_accesses_exit_where_hv_owns_bits() {
    let mut block = block();
    // MOV CR0, RCX.
    let mov = raw(28, 0x100);
    let unsupported = Exit::Unsupported { reason: 28 };
    assert_eq!(decode(&mov, &block).exit, unsupported);
    let owned = Owned {
        mask: 0x20,
        shadow: 0,
    };
    block.set_cr_ownership(owned, owned);
    let exit = Exit::CrAccess {
        cr: 0,
        op: CrOp::Write { gpr: 1 },
    };
    assert_eq!(decode(&mov, &block).exit, exit);
    // MOV CR8, RCX exits only while both CR8 exits are on.
    let mov_cr8 = raw(28, 0x108);
    assert_eq!(decode(&mov_cr8, &block).exit, unsupported);
    block.vmcs.checked.controls.proc1 |= 0x18_0000;
    let exit = Exit::CrAccess {
        cr: 8,
        op: CrOp::Write { gpr: 1 },
    };
    assert_eq!(decode(&mov_cr8, &block).exit, exit);
}

/// The exit that `raw` reports for `block`, once `confirm_cr` checked a control-register access.
fn confirmed(raw: run::Exit, block: &Block) -> Exit {
    confirm_cr(decode(&raw, block), block).exit
}

#[test]
fn cr_accesses_exit_only_as_the_interface_says() {
    let mut block = block();
    let unsupported = Exit::Unsupported { reason: 28 };
    // hv owns CR0's PE and TS, which the guest reads clear and set, and CR4's bit 32.
    let cr0 = Owned {
        mask: 0x9,
        shadow: 0x8,
    };
    let cr4 = Owned {
        mask: 1 << 32,
        shadow: 0,
    };
    block.set_cr_ownership(cr0, cr4);
    // MOV CR0, RCX that keeps PE clear and TS set changes no bit that hv owns.
    block.set_reg(Reg::Gpr(1), 0x8);
    assert_eq!(confirmed(raw(28, 0x100), &block), unsupported);
    // MOV CR4, RCX with bit 32 set: outside 64-bit mode the operand is RCX's low 32 bits, and in
    // it the whole register.
    block.set_reg(Reg::Gpr(1), 1 << 32);
    assert_eq!(confirmed(raw(28, 0x104), &block), unsupported);
    block.set_reg(Reg::Efer, 0x500);
    block.set_reg(Reg::Attributes(Segment::Cs), 0xa09b);
    let mov = Exit::CrAccess {
        cr: 4,
        op: CrOp::Write { gpr: 1 },
    };
    assert_eq!(confirmed(raw(28, 0x104), &block), mov);
    // MOV RCX, CR0 never exits: the guest reads hv's bits from the read shadow.
    assert_eq!(confirmed(raw(28, 0x110), &block), unsupported);
    // LMSW 8 keeps PE clear and TS set, LMSW 9 sets PE, and CLTS clears TS.
    assert_eq!(confirmed(raw(28, 0x8_0030), &block), unsupported);
    let lmsw = Exit::CrAccess {
        cr: 0,
        op: CrOp::Lmsw { source: 9 },
    };
    assert_eq!(confirmed(raw(28, 0x9_0030), &block), lmsw);
    let clts = Exit::CrAccess {
        cr: 0,
        op: CrOp::Clts,
    };
    assert_eq!(confirmed(raw(28, 0x20), &block), clts);
    // With both CR8 exits on, MOVs to and from CR8 pass, and an LMSW or CLTS that names CR8, which
    // `decode` reports as such, is refused.
    block.vmcs.checked.controls.proc1 |= 0x18_0000;
    let cr8 = |op| Exit::CrAccess { cr: 8, op };
    assert_eq!(
        confirmed(raw(28, 0x108), &block),
        cr8(CrOp::Write { gpr: 1 })
    );
    assert_eq!(
        confirmed(raw(28, 0x118), &block),
        cr8(CrOp::Read { gpr: 1 })
    );
    for (qualification, op) in [(0x28, CrOp::Clts), (0x9_0038, CrOp::Lmsw { source: 9 })] {
        assert_eq!(decode(&raw(28, qualification), &block).exit, cr8(op));
        assert_eq!(confirmed(raw(28, qualification), &block), unsupported);
    }
    // Other exits pass through.
    assert_eq!(confirmed(raw(10, 0), &block), Exit::Cpuid);
}

#[test]
fn cr0_accesses_exit_only_at_cpl_0() {
    let mut block = block();
    let unsupported = Exit::Unsupported { reason: 28 };
    // hv owns CR0's TS, which the guest reads set, so CLTS exits, at CPL 0 only.
    let owned = Owned {
        mask: 0x8,
        shadow: 0x8,
    };
    block.set_cr_ownership(owned, owned);
    let clts = Exit::CrAccess {
        cr: 0,
        op: CrOp::Clts,
    };
    assert_eq!(confirmed(raw(28, 0x20), &block), clts);
    // SS's DPL, the CPL, is 3.
    let ss = block.reg(Reg::Attributes(Segment::Ss));
    block.set_reg(Reg::Attributes(Segment::Ss), ss | 0x60);
    assert_eq!(confirmed(raw(28, 0x20), &block), unsupported);
    // Virtual-8086 mode (RFLAGS.VM) runs at CPL 3, whatever SS's DPL says.
    block.set_reg(Reg::Attributes(Segment::Ss), ss);
    block.set_reg(Reg::Rflags, 0x2_0002);
    assert_eq!(confirmed(raw(28, 0x20), &block), unsupported);
}

#[test]
fn an_interrupted_delivery_comes_back_for_redelivery() {
    let mut ept_violation = raw(48, 0x2);
    ept_violation.guest_physical = 0xfee0_0000;
    ept_violation.idt_vectoring_info = 0x8000_0b0e;
    ept_violation.idt_vectoring_error_code = 3;
    let info = decode(&ept_violation, &block());
    let access = Rights {
        read: false,
        write: true,
        execute: false,
    };
    let exit = Exit::NestedFault {
        gpa: 0xfee0_0000,
        access,
        linear: None,
        final_translation: false,
        reserved: false,
    };
    assert_eq!(info.exit, exit);
    let page_fault = Injection::Exception {
        vector: 14,
        error_code: Some(3),
    };
    assert_eq!(info.interrupted, Some(page_fault));
}

#[test]
fn a_nested_fault_carries_its_linear_address_where_the_qualification_says_so() {
    // A write to a linear address's translation (bits 1, 7, and 8), a read of a guest
    // paging-structure entry while translating one (bits 0 and 7), and a read without a valid
    // linear address (bit 0). Only the first is the access's final translation.
    let cases = [
        (0x182, Some((0x7fff_1234, true)), true),
        (0x81, Some((0x7fff_1234, false)), false),
        (0x1, None, false),
    ];
    for (qualification, linear, translation) in cases {
        let mut ept_violation = raw(48, qualification);
        ept_violation.guest_physical = 0x1234_5000;
        ept_violation.guest_linear = 0x7fff_1234;
        let linear = linear.map(|(addr, translated)| Linear { addr, translated });
        let Exit::NestedFault {
            linear: decoded,
            final_translation,
            ..
        } = decode(&ept_violation, &block()).exit
        else {
            panic!("an EPT violation decodes to a nested fault");
        };
        assert_eq!(decoded, linear);
        assert_eq!(final_translation, translation, "{qualification:#x}");
    }
}

#[test]
fn an_instruction_length_beyond_15_bytes_counts_as_none() {
    // No x86 instruction is longer than 15 bytes, so the decoder doesn't pass on a longer one
    // (`ExitInfo::wf`).
    let mut cpuid = raw(10, 0);
    cpuid.instruction_length = 16;
    assert_eq!(decode(&cpuid, &block()).insn_len, 0);
    // An INT3 (a software exception, type 6) whose delivery an EPT violation interrupted.
    let mut ept_violation = raw(48, 0x2);
    ept_violation.idt_vectoring_info = 0x8000_0603;
    ept_violation.instruction_length = 0xffff_ffff;
    let info = decode(&ept_violation, &block());
    let int3 = Injection::Software {
        vector: 3,
        insn_len: 0,
        exception: true,
    };
    assert_eq!((info.insn_len, info.interrupted), (0, Some(int3)));
}

#[test]
fn a_valid_delivery_that_cannot_be_decoded_is_unsupported() {
    // Interruption types 1 and 7 are unused in IDT-vectoring information (§30.2.4).
    for kind in [1, 7] {
        let mut cpuid = raw(10, 0);
        cpuid.idt_vectoring_info = 0x8000_0000 | kind << 8 | 0x20;
        let info = decode(&cpuid, &block());
        assert_eq!(info.exit, Exit::Unsupported { reason: 10 });
        assert_eq!(info.interrupted, None);
    }
    // Without the valid bit, the same type is no delivery.
    let mut cpuid = raw(10, 0);
    cpuid.idt_vectoring_info = 0x720;
    let info = decode(&cpuid, &block());
    assert_eq!((info.exit, info.interrupted), (Exit::Cpuid, None));
}
