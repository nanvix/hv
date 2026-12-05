// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's shadow MTRRs: what it reads, and which writes change it.

use hv_partition::root::mtrr::{Mtrrs, Refusal, Write, variable_count};

/// MTRRs as OVMF leaves them under QEMU: 8 variable ranges, fixed ranges, and WC; MTRRs and fixed
/// ranges enabled with a UC default; WB below 640 KiB, UC for the legacy VGA window, WP for the
/// ROMs above it; one variable range making the low 2 GiB WB.
fn qemu() -> Mtrrs {
    let mut fixed = [0x0606_0606_0606_0606; 11];
    fixed[2] = 0;
    for rom in &mut fixed[3..] {
        *rom = 0x0505_0505_0505_0505;
    }
    let mut variable = [0; 32];
    (variable[0], variable[1]) = (0x6, 0xff_8000_0800);
    Mtrrs::new(0x1d08, 0xc00, fixed, variable, 40).unwrap()
}

#[test]
fn reads_report_the_shadow() {
    let s = qemu();
    assert_eq!(s.read(0xfe), Some(0x508), "no SMRR or PRMRR capability");
    assert_eq!(s.read(0x2ff), Some(0xc00));
    assert_eq!(s.read(0x250), Some(0x0606_0606_0606_0606));
    assert_eq!(s.read(0x259), Some(0));
    assert_eq!(s.read(0x26f), Some(0x0505_0505_0505_0505));
    assert_eq!(
        (s.read(0x200), s.read(0x201)),
        (Some(0x6), Some(0xff_8000_0800))
    );
    assert_eq!(s.read(0x20f), Some(0));
    assert_eq!(s.read(0x210), None, "only 8 variable ranges");
    assert_eq!(s.read(0x251), None);
}

#[test]
fn valid_writes_change_the_shadow() {
    let mut s = qemu();
    assert_eq!(s.write(0x2ff, 0xc00), Write::Unchanged);
    assert_eq!(s.write(0x2ff, 0x806), Write::Changed);
    assert_eq!(s.read(0x2ff), Some(0x806));
    assert_eq!(
        s.write(0x202, 0xe000_0001),
        Write::Changed,
        "WC framebuffer"
    );
    assert_eq!(s.write(0x203, 0xff_f000_0800), Write::Changed);
    assert_eq!(s.write(0x268, 0x0001_0406_0500_0600), Write::Changed);
    assert_eq!(s.read(0x268), Some(0x0001_0406_0500_0600));
}

#[test]
fn invalid_writes_raise_gp_and_change_nothing() {
    let mut s = qemu();
    let cases = [
        (0xfe, 0x508),
        (0x2ff, 0xc02),
        (0x2ff, 0x1c00),
        (0x2ff, 0x300),
        (0x250, 0x0606_0606_0606_0703),
        (0x200, 0x106),
        (0x200, 0x100_0000_0006),
        (0x201, 0x400),
        (0x201, 0x100_0000_0800),
        (0x210, 0x6),
        (0x251, 0),
    ];
    for (msr, value) in cases {
        assert_eq!(s.write(msr, value), Write::Gp, "{msr:#x} {value:#x}");
    }
    assert_eq!(s.read(0x2ff), Some(0xc00));
    assert_eq!(s.read(0x200), Some(0x6));
}

#[test]
fn capabilities_limit_the_shadow() {
    let no_wc_or_fixed = Mtrrs::new(0x08, 0, [0; 11], [0; 32], 40).unwrap();
    let mut s = no_wc_or_fixed;
    assert_eq!(s.write(0x200, 0x1), Write::Gp, "WC without the capability");
    assert_eq!((s.read(0x250), s.write(0x250, 0)), (None, Write::Gp));
    let many = Mtrrs::new(0x20, 0, [0; 11], [0; 32], 40).unwrap();
    assert_eq!(many.read(0xfe), Some(0x10));
    let wide = Mtrrs::new(0x08, 0, [0; 11], [0; 32], 53).err();
    assert_eq!(wide, Some(Refusal::Maxphyaddr(53)));
}

#[test]
fn refusals_give_hvs_lines() {
    assert_eq!(variable_count(0x510), Ok(16));
    let refusals = [
        (
            variable_count(0x511).err(),
            "hv refuses to start: 17 variable MTRRs, more than the root's 16",
        ),
        (
            Mtrrs::new(0x08, 0, [0; 11], [0; 32], 31).err(),
            "hv refuses to start: MAXPHYADDR is 31 bits",
        ),
    ];
    for (refusal, line) in refusals {
        let found = refusal.map(|refusal| refusal.to_string());
        assert_eq!(found.as_deref(), Some(line));
    }
}
