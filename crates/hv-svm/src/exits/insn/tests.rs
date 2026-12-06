// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::boxed::Box;

use hv_hwspec::svm::caps::SvmCaps;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::event::Injection;
use hv_virt::exit::Exit;
use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::Tracked;

use super::complete;
use crate::block::{Block, GuestBits};
use crate::exits::Handled;
use crate::filter::{EferExits, Filter, Maps};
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
/// 1000h, with CR4.OSXSAVE set, and intercepts nothing.
fn block() -> Block {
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
    // PG, WP, NE, ET, MP, and PE; OSXSAVE and PAE; LMA, LME, NXE, and SCE; a 64-bit code segment
    // and a data segment at DPL 0.
    set(
        &mut b,
        &[
            (Reg::Cr0, 0x8001_0033),
            (Reg::Cr4, 0x4_0020),
            (Reg::Efer, 0xd01),
        ],
    );
    set(
        &mut b,
        &[
            (Reg::Attributes(Name::Cs), 0x209b),
            (Reg::Attributes(Name::Ss), 0x93),
        ],
    );
    set(&mut b, &[(Reg::Rip, 0x1000)]);
    b
}

fn set(b: &mut Block, regs: &[(Reg, u64)]) {
    for (r, v) in regs {
        b.set_reg(*r, *v);
    }
}

/// `block`'s guest in 32-bit protected mode, or in real mode if `real`.
fn legacy(real: bool) -> Block {
    let mut b = block();
    let cr0 = if real { 0x10 } else { 0x11 };
    set(&mut b, &[(Reg::Cr0, cr0), (Reg::Cr4, 0), (Reg::Efer, 0)]);
    set(&mut b, &[(Reg::Attributes(Name::Cs), 0x409b)]);
    b
}

fn run(b: &mut Block, code: u64, info1: u64, info2: u64, bytes: &[u8]) -> (Handled, u8) {
    complete(b, &caps(), code, info1, info2, bytes)
}

fn exit(e: Exit) -> Handled {
    Handled::Exit(e)
}

/// The software exception of INT1, INT3, or INTO, as the interface reports it.
fn software(vector: u8) -> Handled {
    let (error_code, payload, software) = (None, 0, true);
    exit(Exit::Exception {
        vector,
        error_code,
        payload,
        software,
    })
}

fn raise(vector: u8, error_code: Option<u32>) -> Handled {
    Handled::Raise { vector, error_code }
}

const NONE: (Handled, u8) = (Handled::Unsupported, 0);

#[test]
fn the_interfaces_exits_carry_their_lengths() {
    let cases: [(u64, &[u8], Exit); 8] = [
        (0x72, &[0x0f, 0xa2], Exit::Cpuid),
        (0x78, &[0xf4], Exit::Hlt),
        (0x77, &[0xf3, 0x90], Exit::Pause),
        (0x76, &[0x0f, 0x08], Exit::Invd),
        // WBNOINVD exits as WBINVD.
        (0x89, &[0xf3, 0x0f, 0x09], Exit::Wbinvd),
        (0x6f, &[0x0f, 0x33], Exit::Rdpmc),
        (0x8a, &[0x0f, 0x01, 0xc8], Exit::Monitor),
        (0x8b, &[0x0f, 0x01, 0xc9], Exit::Mwait),
    ];
    for (code, bytes, e) in cases {
        assert_eq!(
            run(&mut block(), code, 0, 0, bytes),
            (exit(e), bytes.len() as u8)
        );
    }
}

#[test]
fn bytes_of_another_kind_or_of_none_are_unsupported() {
    let mut b = block();
    // CPUID's bytes at HLT's exit, UD2's at CPUID's, and RDMSR's at a WRMSR's exit.
    assert_eq!(run(&mut b, 0x78, 0, 0, &[0x0f, 0xa2]), NONE);
    assert_eq!(run(&mut b, 0x72, 0, 0, &[0x0f, 0x0b]), NONE);
    assert_eq!(run(&mut b, 0x7c, 1, 0, &[0x0f, 0x32]), NONE);
}

#[test]
fn a_lock_that_the_instruction_cant_take_raises_ud() {
    let mut b = block();
    assert_eq!(
        run(&mut b, 0x72, 0, 0, &[0xf0, 0x0f, 0xa2]),
        (raise(6, None), 3)
    );
    assert_eq!(
        run(&mut b, 0x81, 0, 0, &[0xf0, 0x0f, 0x01, 0xd9]),
        (raise(6, None), 4)
    );
    // LOCK MOV EAX, CR0 is MOV from CR8, which goes to the CR hook.
    assert_eq!(run(&mut b, 0x08, 0, 0, &[0xf0, 0x0f, 0x20, 0xc0]).1, 4);
}

#[test]
fn monitorx_and_mwaitx_raise_ud() {
    let mut b = block();
    assert_eq!(
        run(&mut b, 0x8a, 0, 0, &[0x0f, 0x01, 0xfa]),
        (raise(6, None), 3)
    );
    assert_eq!(
        run(&mut b, 0x8b, 0, 0, &[0x0f, 0x01, 0xfb]),
        (raise(6, None), 3)
    );
}

#[test]
fn xsetbv_checks_what_vmx_checks_before_its_exit() {
    let xsetbv: &[u8] = &[0x0f, 0x01, 0xd1];
    let mut b = block();
    assert_eq!(run(&mut b, 0x8d, 0, 0, xsetbv), (exit(Exit::Xsetbv), 3));
    // At CPL 3.
    set(&mut b, &[(Reg::Attributes(Name::Ss), 0xf3)]);
    assert_eq!(run(&mut b, 0x8d, 0, 0, xsetbv), (raise(13, Some(0)), 3));
    // With CR4.OSXSAVE clear, #UD comes first.
    set(&mut b, &[(Reg::Cr4, 0x20)]);
    assert_eq!(run(&mut b, 0x8d, 0, 0, xsetbv), (raise(6, None), 3));
}

#[test]
fn xsetbv_raises_gp_for_rflags_vm_only_in_virtual_8086_mode() {
    let xsetbv: &[u8] = &[0x0f, 0x01, 0xd1];
    let mut b = block();
    // RFLAGS.VM alone isn't virtual-8086 mode: long mode ignores it.
    set(&mut b, &[(Reg::Rflags, 0x2_0002)]);
    assert_eq!(run(&mut b, 0x8d, 0, 0, xsetbv), (exit(Exit::Xsetbv), 3));
    // In protected mode outside long mode, it is.
    set(&mut b, &[(Reg::Efer, 0)]);
    assert_eq!(run(&mut b, 0x8d, 0, 0, xsetbv), (raise(13, Some(0)), 3));
}

#[test]
fn int3_and_into_exit_as_software_exceptions() {
    assert_eq!(run(&mut block(), 0x43, 0, 0, &[0xcc]), (software(3), 1));
    // INTO is invalid in 64-bit code.
    assert_eq!(run(&mut block(), 0x44, 0, 0, &[0xce]), NONE);
    assert_eq!(
        run(&mut legacy(false), 0x44, 0, 0, &[0xce]),
        (software(4), 1)
    );
}

#[test]
fn icebp_exits_where_db_does_and_is_delivered_elsewhere() {
    let (vector, insn_len, exception) = (1, 1, true);
    let delivered = Handled::Deliver(Injection::Software {
        vector,
        insn_len,
        exception,
    });
    let mut b = block();
    assert_eq!(run(&mut b, 0x88, 0, 0, &[0xf1]), (delivered, 1));
    let x = b.intercepts();
    b.set_intercepts(Intercepts {
        exceptions: 1 << 1,
        ..x
    });
    assert_eq!(run(&mut b, 0x88, 0, 0, &[0xf1]), (software(1), 1));
}

#[test]
fn the_hooks_take_their_instructions_with_their_lengths() {
    let mut b = block();
    // MOV RAX, CR0, and SMSW AX, whose 66h makes it 4 bytes.
    assert_eq!(run(&mut b, 0x00, 0, 0, &[0x0f, 0x20, 0xc0]).1, 3);
    assert_eq!(run(&mut b, 0x00, 0, 0, &[0x66, 0x0f, 0x01, 0xe0]).1, 4);
    // RDMSR and WRMSR of ECX's MSR, and VMMCALL.
    set(&mut b, &[(Reg::Gpr(1), 0x10)]);
    let msr = |write| exit(Exit::Msr { msr: 0x10, write });
    assert_eq!(run(&mut b, 0x7c, 0, 0, &[0x0f, 0x32]), (msr(false), 2));
    assert_eq!(run(&mut b, 0x7c, 1, 0, &[0x0f, 0x30]), (msr(true), 2));
    assert_eq!(
        run(&mut b, 0x81, 0, 0, &[0x0f, 0x01, 0xd9]),
        (exit(Exit::Hypercall), 3)
    );
}

#[test]
fn port_io_is_as_exitinfo_says_with_its_length_from_the_next_rip() {
    // OUT DX, AL to port 3F8h: SZ8 (bit 4) and A64 (bit 9), with the port in bits 31:16.
    let info1 = (0x3f8 << 16) | (1 << 9) | (1 << 4);
    let (port, size, write, string, rep) = (0x3f8, 1, true, false, false);
    let out = exit(Exit::PortIo {
        port,
        size,
        write,
        string,
        rep,
    });
    let mut b = block();
    assert_eq!(run(&mut b, 0x7b, info1, 0x1001, &[0xee]), (out, 1));
    assert_eq!(
        run(&mut b, 0x7b, info1, 0x1002, &[0xf0, 0xee]),
        (raise(6, None), 2)
    );
    // A next RIP that gives no length, and EXITINFO1 without an operand size.
    assert_eq!(run(&mut b, 0x7b, info1, 0x1000, &[0xee]), NONE);
    assert_eq!(run(&mut b, 0x7b, 0x3f8 << 16, 0x1001, &[0xee]), NONE);
    // REP INSW from port 60h, in real mode at IP FFFFh: the next IP is EIP's, past FFFFh, as
    // the completion retires the instruction, and one that wrapped at 16 bits gives no length.
    let info1 = (0x60 << 16) | (1 << 7) | (1 << 5) | (1 << 3) | (1 << 2) | 1;
    let (port, size, write, string, rep) = (0x60, 2, false, true, true);
    let ins = exit(Exit::PortIo {
        port,
        size,
        write,
        string,
        rep,
    });
    let mut b = legacy(true);
    set(&mut b, &[(Reg::Rip, 0xffff)]);
    assert_eq!(run(&mut b, 0x7b, info1, 0x1_0001, &[0xf3, 0x6d]), (ins, 2));
    assert_eq!(run(&mut b, 0x7b, info1, 0x1, &[0xf3, 0x6d]), NONE);
    // In 16-bit code too, a next IP 64 KiB and 2 bytes on is no 2-byte instruction's.
    set(&mut b, &[(Reg::Rip, 0x1000)]);
    assert_eq!(run(&mut b, 0x7b, info1, 0x1_1002, &[0xf3, 0x6d]), NONE);
}

#[test]
fn port_io_finds_a_lock_anywhere_before_its_last_byte_and_needs_those_bytes() {
    // OUT DX, AL to port 3F8h, as above.
    let info1 = (0x3f8 << 16) | (1 << 9) | (1 << 4);
    let mut b = block();
    // A LOCK after a REX, which it voids, is still a LOCK.
    assert_eq!(
        run(&mut b, 0x7b, info1, 0x1003, &[0x48, 0xf0, 0xee]),
        (raise(6, None), 3)
    );
    // A fetch that stops before the instruction's last byte can't rule a LOCK out.
    assert_eq!(run(&mut b, 0x7b, info1, 0x1003, &[0x66]), NONE);
    // OUT F0h, AL: the port, in the last byte, isn't a LOCK.
    let info1 = (0xf0 << 16) | (1 << 9) | (1 << 4);
    let out = exit(Exit::PortIo {
        port: 0xf0,
        size: 1,
        write: true,
        string: false,
        rep: false,
    });
    assert_eq!(run(&mut b, 0x7b, info1, 0x1002, &[0xe6, 0xf0]), (out, 2));
}
