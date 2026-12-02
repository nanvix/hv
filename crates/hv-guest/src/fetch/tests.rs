// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

const LMA: u64 = 1 << 10;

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
