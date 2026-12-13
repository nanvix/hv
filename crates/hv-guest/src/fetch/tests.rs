// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::testing::TestMemory;

const LMA: u64 = 1 << 10;
const P: u64 = 1;
const RW: u64 = 1 << 1;
const XD: u64 = 1 << 63;
const FEATURES: Features = Features {
    maxphyaddr: 46,
    page_1g: true,
    pse36: true,
    amd: false,
};
/// An instruction that starts 8 bytes before the end of its 4-KByte page.
const LA: u64 = 0x0000_7f00_0040_0ff8;
const INSN: [u8; 15] = [
    0x48, 0x8b, 0x84, 0x24, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0x90, 0xa0, 0xb0,
];

/// Registers with paging off and IA32_EFER = `efer`.
fn regs(efer: u64) -> Regs {
    Regs {
        cr0: 1,
        cr3: 0,
        cr4: 0,
        efer,
        pdptes: [0; 4],
        pkru: 0,
        pkrs: 0,
    }
}

fn code(base: u64, limit: u32, long: bool, default_big: bool) -> CodeSegment {
    CodeSegment {
        base,
        limit,
        long,
        default_big,
    }
}

#[test]
fn real_and_protected_mode_add_the_base_and_check_the_limit() {
    let real_mode = code(0xf_0000, 0xffff, false, false);
    assert_eq!(
        byte_linear_addr(&regs(0), &real_mode, 0xfff0, 14),
        Some(0xf_fffe)
    );
    assert_eq!(byte_linear_addr(&regs(0), &real_mode, 0xfffa, 6), None);
    let flat = code(0xffff_fffc, u32::MAX, false, true);
    assert_eq!(byte_linear_addr(&regs(0), &flat, 0, 3), Some(0xffff_ffff));
    assert_eq!(byte_linear_addr(&regs(0), &flat, 0, 4), Some(0));
    assert_eq!(byte_linear_addr(&regs(0), &flat, u32::MAX as u64, 1), None);
}

#[test]
fn compatibility_mode_truncates_and_64_bit_mode_uses_rip() {
    let compat = code(0x1000, u32::MAX, false, true);
    assert_eq!(
        byte_linear_addr(&regs(LMA), &compat, 0xffff_f000, 2),
        Some(2)
    );
    let long = code(0x1000, 0, true, false);
    let rip = 0xffff_8000_0000_0000;
    assert_eq!(byte_linear_addr(&regs(LMA), &long, rip, 14), Some(rip + 14));
    assert_eq!(byte_linear_addr(&regs(LMA), &long, u64::MAX - 1, 2), None);
    assert_eq!(byte_linear_addr(&regs(0), &long, rip, 0), None);
}

/// Writes `bytes` at `gpa`.
fn write_bytes(mem: &mut TestMemory, gpa: u64, bytes: &[u8]) {
    for (gpa, byte) in (gpa..).zip(bytes) {
        let shift = 8 * (gpa & 7);
        let word = mem.read_u64(gpa & !7).unwrap() & !(0xff << shift);
        mem.write(gpa & !7, word | (u64::from(*byte) << shift));
    }
}

/// 4-level paging that maps the page of `LA` with PTE `first` and the next page with `second`,
/// with `INSN` split across 0x8ff8 and 0x5000.
fn long_mode(first: u64, second: u64) -> (TestMemory, Regs) {
    let mut mem = TestMemory::default();
    let index = |level: u64| (LA >> (12 + 9 * (level - 1))) & 0x1ff;
    mem.write(0x1000 + 8 * index(4), 0x2000 | P | RW);
    mem.write(0x2000 + 8 * index(3), 0x3000 | P | RW);
    mem.write(0x3000 + 8 * index(2), 0x4000 | P | RW);
    mem.write(0x4000 + 8 * index(1), first);
    mem.write(0x4000 + 8 * (index(1) + 1), second);
    write_bytes(&mut mem, 0x8ff8, &INSN[..8]);
    write_bytes(&mut mem, 0x5000, &INSN[8..]);
    let efer = (1 << 8) | LMA | (1 << 11);
    let regs = Regs {
        cr0: (1 << 31) | 1,
        cr3: 0x1000,
        cr4: 1 << 5,
        ..regs(efer)
    };
    (mem, regs)
}

fn fetch64(mem: &TestMemory, regs: &Regs, cpl3: bool) -> Fetched {
    fetch(mem, &FEATURES, regs, &code(0, 0, true, false), LA, cpl3)
}

#[test]
fn fetches_cross_page_boundaries() {
    let (mem, regs) = long_mode(0x8000 | P, 0x5000 | P);
    assert_eq!(
        fetch64(&mem, &regs, false),
        Fetched {
            bytes: INSN,
            len: 15
        }
    );
}

#[test]
fn fetches_stop_at_the_first_byte_hv_cant_fetch() {
    let mut first_page = [0; 15];
    first_page[..8].copy_from_slice(&INSN[..8]);
    let stops_at_8 = Fetched {
        bytes: first_page,
        len: 8,
    };
    let (mem, regs) = long_mode(0x8000 | P, 0x5000);
    assert_eq!(fetch64(&mem, &regs, false), stops_at_8);
    let (mem, regs) = long_mode(0x8000 | P, 0x5000 | P | XD);
    assert_eq!(fetch64(&mem, &regs, false), stops_at_8);
    let (mut mem, regs) = long_mode(0x8000 | P, 0x5000 | P);
    mem.hide(0x5000);
    assert_eq!(fetch64(&mem, &regs, false), stops_at_8);
    assert_eq!(fetch64(&mem, &regs, true).len, 0);
}

#[test]
fn unpaged_fetches_follow_segmentation() {
    let mut mem = TestMemory::default();
    write_bytes(&mut mem, 0xf_fffa, &INSN[..6]);
    let real_mode = code(0xf_0000, 0xffff, false, false);
    let fetched = fetch(&mem, &FEATURES, &regs(0), &real_mode, 0xfffa, false);
    assert_eq!((fetched.len, &fetched.bytes[..6]), (6, &INSN[..6]));
    write_bytes(&mut mem, 0xffff_fffc, &INSN[..4]);
    write_bytes(&mut mem, 0, &INSN[4..]);
    let flat = code(0xffff_fffc, u32::MAX, false, true);
    let fetched = fetch(&mem, &FEATURES, &regs(0), &flat, 0, false);
    assert_eq!(
        fetched,
        Fetched {
            bytes: INSN,
            len: 15
        }
    );
}
