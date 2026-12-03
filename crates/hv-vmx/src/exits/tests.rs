// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use hv_virt::block::ControlBlock;
use hv_virt::guest::{Owned, Reg};

use super::*;
use crate::caps::discover;
use crate::filter::{Bitmaps, Filter};
use crate::fixtures::{NESTED, host};

/// A block under nested VMX whose filter intercepts COM1's data port and no covered MSR.
fn block() -> Block {
    let caps = discover(&NESTED).unwrap();
    let mut bitmaps = Box::new(Bitmaps {
        io: [0; 1024],
        msr: [0; 512],
    });
    bitmaps.io[0x3f8 / 64] = 1 << (0x3f8 % 64);
    let bitmaps: &'static Bitmaps = Box::leak(bitmaps);
    // SAFETY: the test never hands the filter or the block to a processor.
    unsafe {
        let filter = Filter::new(bitmaps, 0x30_0000);
        Block::new(&caps, host(), 0x40_0000, &filter, false)
    }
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
<<<<<<< HEAD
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
    assert_eq!((info.exit, info.reason), (Exit::MachineCheck, 0));
}

#[test]
||||||| merged common ancestors
=======
>>>>>>> origin/main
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
    // linear address (bit 0).
    let cases = [
        (0x182, Some((0x7fff_1234, true))),
        (0x81, Some((0x7fff_1234, false))),
        (0x1, None),
    ];
    for (qualification, linear) in cases {
        let mut ept_violation = raw(48, qualification);
        ept_violation.guest_physical = 0x1234_5000;
        ept_violation.guest_linear = 0x7fff_1234;
        let linear = linear.map(|(addr, translated)| Linear { addr, translated });
        let Exit::NestedFault {
            linear: decoded, ..
        } = decode(&ept_violation, &block()).exit
        else {
            panic!("an EPT violation decodes to a nested fault");
        };
        assert_eq!(decoded, linear);
    }
}

#[test]
<<<<<<< HEAD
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
||||||| merged common ancestors
=======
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
>>>>>>> origin/main
}
