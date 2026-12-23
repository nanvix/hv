// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec::Vec;

use hv_hwspec::insn::Mode;
use hv_hwspec::insn::mov::{Gpr, Mov};
use hv_partition::hvctl::device::Device;
use hv_partition::hvctl::message::{Delivery, Ipi};
use hv_partition::root::cpus::RootCpus;
use hv_virt::block::ControlBlock;
use hv_virt::exit::Exit;
use hv_virt::guest::{Reg, Segment};
use hv_virt::nested::Rights;

use super::super::tests::{Block, ENTER, GP, RIP, root};
use super::{access, claims, code_mode, decode_mov, loaded, store_value};

/// The ECAM range, 1-MiB-aligned, and the register window, 8-KiB-aligned.
const ECAM: u64 = 0xe010_0000;
const WINDOW: u64 = 0x7ffe_c000;

/// The root's vCPUs, with x2APIC IDs 0, 2, and 6.
const CPUS: [Option<u32>; 3] = [Some(0), Some(2), Some(6)];

/// hv's deliveries, in order.
#[derive(Default)]
struct Log(Vec<Option<Ipi>>);

impl Delivery for Log {
    fn deliver(&mut self, ipi: Option<Ipi>) {
        self.0.push(ipi);
    }
}

/// The device, with three entries, and the root VP whose accesses reach it.
struct Machine {
    block: Block,
    device: Device,
    cpus: RootCpus<'static>,
    log: Log,
}

impl Machine {
    /// A root VP in 64-bit mode, with RAX holding `gpa`.
    fn new(gpa: u64) -> Machine {
        let mut block = root();
        block.set_reg(Reg::Gpr(0), gpa);
        Machine {
            block,
            device: Device::new(ECAM, WINDOW, 3),
            cpus: RootCpus::new(&CPUS).unwrap(),
            log: Log::default(),
        }
    }

    fn access(&mut self, gpa: u64, write: bool, bytes: &[u8]) -> super::Next {
        access(
            &mut self.block,
            gpa,
            write,
            bytes,
            &mut self.device,
            &self.cpus,
            &mut self.log,
        )
    }

    /// The root VP's `index`th general-purpose register.
    fn gpr(&self, index: u8) -> u64 {
        self.block.reg(Reg::Gpr(index))
    }
}

fn fault(gpa: u64, access: Rights, final_translation: bool) -> Exit {
    Exit::NestedFault {
        gpa,
        access,
        linear: None,
        final_translation,
        reserved: false,
    }
}

const READ: Rights = Rights {
    read: true,
    write: false,
    execute: false,
};

const RAX: Gpr = Gpr {
    index: 0,
    high: false,
};

/// The root's code: 64-bit with EFER.LMA and CS.L, 16-bit in real mode and virtual-8086 mode, and
/// otherwise as CS.D says.
#[test]
fn decodes_in_the_roots_mode() {
    let mut b = root();
    assert!(matches!(code_mode(&b), Mode::Long));
    b.set_reg(Reg::Attributes(Segment::Cs), 0xc09b);
    assert!(matches!(code_mode(&b), Mode::Legacy { d: true }));
    b.set_reg(Reg::Efer, 0);
    b.set_reg(Reg::Rflags, 0x2_0002);
    assert!(matches!(code_mode(&b), Mode::Legacy { d: false }));
    b.set_reg(Reg::Rflags, 0x2);
    assert!(matches!(code_mode(&b), Mode::Legacy { d: true }));
    b.set_reg(Reg::Cr0, 0x10);
    assert!(matches!(code_mode(&b), Mode::Legacy { d: false }));
}

/// The same bytes are different MOVs in 64-bit and 16-bit code, and LOCK makes them none.
#[test]
fn finds_the_mov_in_the_roots_code() {
    let mut b = root();
    let rax = |index: u8, high: bool| index == 0 && !high;
    // mov rax, [rax]
    let rex_w = [0x48, 0x8b, 0x00];
    assert!(matches!(
        decode_mov(&b, &rex_w),
        Some((Mov::Load { size: 8, dst: Gpr { index, high } }, 3)) if rax(index, high)
    ));
    // mov word [rax + 4], 2
    let imm = [0x66, 0xc7, 0x40, 0x04, 0x02, 0x00];
    assert!(matches!(
        decode_mov(&b, &imm),
        Some((Mov::StoreImm { size: 2, imm: 2 }, 6))
    ));
    assert!(decode_mov(&b, &[0xf0, 0x89, 0x00]).is_none());
    assert!(decode_mov(&b, &[0x0f, 0x0b]).is_none());
    // In 16-bit code, 48h is DEC AX, and 8Bh 07h is mov ax, [bx].
    b.set_reg(Reg::Cr0, 0x10);
    b.set_reg(Reg::Efer, 0);
    b.set_reg(Reg::Attributes(Segment::Cs), 0x9b);
    assert!(decode_mov(&b, &rex_w).is_none());
    assert!(matches!(
        decode_mov(&b, &[0x8b, 0x07]),
        Some((Mov::Load { size: 2, dst: Gpr { index, high } }, 2)) if rax(index, high)
    ));
}
/// A load keeps the register's other bits for a byte or a word, zero-extends a doubleword, and
/// replaces the whole register for a quadword; AH takes bits 15:8.
#[test]
fn loads_write_their_register_as_the_processor_does() {
    let old = 0x1111_2222_3333_4444;
    let v = 0x5555_6666_7777_8899;
    let ah = Gpr {
        index: 0,
        high: true,
    };
    assert_eq!(
        [
            loaded(old, v, 1, &RAX),
            loaded(old, v, 1, &ah),
            loaded(old, v, 2, &RAX),
            loaded(old, v, 4, &RAX),
            loaded(old, v, 8, &RAX),
        ],
        [
            0x1111_2222_3333_4499,
            0x1111_2222_3333_9944,
            0x1111_2222_3333_8899,
            0x7777_8899,
            v
        ]
    );
}

/// A store writes the register's low bytes, or bits 15:8 for AH.
#[test]
fn stores_take_their_registers_low_bytes() {
    let r = 0x1111_2222_3333_4455;
    let ah = Gpr {
        index: 0,
        high: true,
    };
    assert_eq!(
        [
            store_value(1, &RAX, r),
            store_value(1, &ah, r),
            store_value(2, &RAX, r),
            store_value(4, &RAX, r),
            store_value(8, &RAX, r),
        ],
        [0x55, 0x44, 0x4455, 0x3333_4455, r]
    );
}

/// The device takes the root's data accesses at its two ranges, and nothing else: not an
/// instruction fetch, not a fault on a walk of the root's page tables, not one with a reserved bit,
/// and not another address.
#[test]
fn claims_data_accesses_at_its_ranges() {
    let device = Device::new(ECAM, WINDOW, 3);
    let write = Rights {
        read: false,
        write: true,
        execute: false,
    };
    let fetch = Rights {
        read: true,
        write: false,
        execute: true,
    };
    let at = |gpa, access, last| claims(&device, &fault(gpa, access, last));
    assert!(at(ECAM, READ, true));
    assert!(at(ECAM + 0xf_fffc, write, true));
    assert!(at(WINDOW + 0x1ffc, READ, true));
    assert!(!at(ECAM, READ, false));
    assert!(!at(ECAM, fetch, true));
    assert!(!at(ECAM + 0x10_0000, READ, true));
    assert!(!at(WINDOW + 0x2000, write, true));
    assert!(!claims(&device, &Exit::NestedMisconfig { gpa: ECAM }));
    let mut refused = fault(ECAM, READ, true);
    if let Exit::NestedFault { reserved, .. } = &mut refused {
        *reserved = true;
    }
    assert!(!claims(&device, &refused));
}

/// `mov eax, [rax]` reads function 0's IDs into EAX, which zero-extends them, and completes.
#[test]
fn a_load_writes_its_register_and_completes() {
    let mut m = Machine::new(ECAM);
    m.block.set_reg(Reg::Gpr(0), ECAM | 0xffff_ffff_0000_0000);
    assert_eq!(m.access(ECAM, false, &[0x8b, 0x00]), ENTER);
    assert_eq!(m.gpr(0), 0x6876_1414);
    assert_eq!(m.block.reg(Reg::Rip), RIP + 2);
}

/// Byte and word loads keep the register's other bits; `mov ah, [rax]` loads bits 15:8.
#[test]
fn narrow_loads_keep_the_other_bits() {
    let mut m = Machine::new(ECAM);
    m.block.set_reg(Reg::Gpr(1), 0x1111_2222_3333_4444);
    assert_eq!(m.access(ECAM, false, &[0x8a, 0x20]), ENTER);
    assert_eq!(m.gpr(0) & !0xff00, ECAM & !0xff00);
    assert_eq!((m.gpr(0) >> 8) & 0xff, 0x14);
    // mov cx, [rax + 2]
    m.block.set_reg(Reg::Gpr(0), ECAM);
    assert_eq!(m.access(ECAM + 2, false, &[0x66, 0x8b, 0x48, 0x02]), ENTER);
    assert_eq!(m.gpr(1), 0x1111_2222_3333_6876);
    assert_eq!(m.block.reg(Reg::Rip), RIP + 6);
}

/// Stores, from a register or an immediate, reach the device: `mov word [rax + 4], 2` sets Memory
/// Space Enable, which decodes the window, where `mov [rax], ecx` writes entry 0's address.
#[test]
fn stores_reach_the_device() {
    let mut m = Machine::new(ECAM);
    assert_eq!(
        m.access(ECAM + 4, true, &[0x66, 0xc7, 0x40, 0x04, 0x02, 0x00]),
        ENTER
    );
    assert_eq!(m.device.read(ECAM + 4, 2), Ok(2));
    m.block.set_reg(Reg::Gpr(0), WINDOW);
    m.block.set_reg(Reg::Gpr(1), 0xdead_beef_fee0_0000);
    assert_eq!(m.access(WINDOW, true, &[0x89, 0x08]), ENTER);
    assert_eq!(m.device.read(WINDOW, 4), Ok(0xfee0_0000));
    assert!(m.log.0.is_empty());
    assert_eq!(m.block.reg(Reg::Rip), RIP + 8);
}

/// hv raises #GP, leaving the root on the instruction and the device as it was, for an access
/// that the device refuses, bytes that encode no MOV, and a MOV whose direction isn't the
/// exit's.
#[test]
fn raises_gp_for_what_it_doesnt_serve() {
    for (gpa, write, bytes) in [
        // mov rax, [rax]: the ECAM range takes no 8-byte access.
        (ECAM, false, &[0x48, 0x8b, 0x00][..]),
        // mov byte [rax], 1: the window takes no byte.
        (WINDOW, true, &[0xc6, 0x00, 0x01][..]),
        // ud2
        (ECAM, false, &[0x0f, 0x0b][..]),
        // lock mov [rax], eax
        (ECAM, true, &[0xf0, 0x89, 0x00][..]),
        // A load on a write's exit, and a store on a read's.
        (ECAM + 4, true, &[0x8b, 0x00][..]),
        (ECAM + 4, false, &[0x89, 0x00][..]),
        (ECAM + 4, false, &[0x66, 0xc7, 0x00, 0x02, 0x00][..]),
    ] {
        let mut m = Machine::new(gpa);
        let before = m.device.read(ECAM + 4, 2);
        assert_eq!(m.access(gpa, write, bytes), GP, "{bytes:x?}");
        assert_eq!(m.block.reg(Reg::Rip), RIP);
        assert_eq!(m.block.reg(Reg::Rflags) & 0x1_0000, 0x1_0000);
        assert_eq!(m.gpr(0), gpa);
        assert_eq!(m.device.read(ECAM + 4, 2), before);
    }
}

/// In 16-bit code, `mov ax, [bx]` loads 2 bytes, and RIP wraps at 32 bits.
#[test]
fn loads_in_16_bit_code() {
    let mut m = Machine::new(0);
    m.block.set_reg(Reg::Cr0, 0x10);
    m.block.set_reg(Reg::Efer, 0);
    m.block.set_reg(Reg::Attributes(Segment::Cs), 0x9b);
    m.block.set_reg(Reg::Rip, 0xffff_fffe);
    assert_eq!(m.access(ECAM, false, &[0x8b, 0x07]), ENTER);
    assert_eq!(m.gpr(0), 0x1414);
    assert_eq!(m.block.reg(Reg::Rip), 0);
}
