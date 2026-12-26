// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::gas::SYSTEM_MEMORY;
use crate::testing::{Memory, table};

/// Where the tests' DSDT lies.
const DSDT_AT: u64 = 0x7fb7_a000;

/// `Name (_S5_, Package (2) { 7, 5 })`.
const S5_AML: [u8; 12] = [
    0x08, 0x5f, 0x53, 0x35, 0x5f, 0x12, 0x06, 0x02, 0x0a, 0x07, 0x0a, 0x05,
];

/// A register in address space `space_id`, 2 bytes at `address`.
fn reg(space_id: u8, address: u64) -> Option<GenericAddress> {
    Some(GenericAddress {
        space_id,
        bit_width: 16,
        bit_offset: 0,
        access_size: 2,
        address,
    })
}

/// An ACPI 6.5 FADT that names only what QEMU's q35 names for sleep: PM1a's control block at port
/// 604h, 2 bytes long, in both of its fields, and the DSDT at `DSDT_AT`.
fn fadt() -> Fadt {
    let mut body = vec![0; 276 - HEADER_LEN];
    let mut put = |off: usize, value: &[u8]| {
        body[off - HEADER_LEN..off - HEADER_LEN + value.len()].copy_from_slice(value)
    };
    put(40, &(DSDT_AT as u32).to_le_bytes());
    put(64, &0x604u32.to_le_bytes());
    put(89, &[2]);
    put(140, &DSDT_AT.to_le_bytes());
    put(172, &[SYSTEM_IO, 16, 0, 2]);
    put(176, &0x604u64.to_le_bytes());
    Fadt::parse(&table(b"FACP", 6, &body)).unwrap()
}

/// The DSDT at `DSDT_AT`, whose AML defines \_S5_.
fn memory() -> Memory {
    Memory(vec![(DSDT_AT, table(b"DSDT", 2, &S5_AML))])
}

fn controls(pm1a: Option<u16>, pm1b: Option<u16>, smi: Option<Smi>) -> Controls {
    let pm1 = |port: Option<u16>| port.map(|port| Pm1 { port, len: 2 });
    let (pm1a, pm1b, s5) = (pm1(pm1a), pm1(pm1b), Some((7, 5)));
    Controls {
        pm1a,
        pm1b,
        smi,
        s5,
    }
}

/// Each field that isn't 0 names a PM1 control register, and hv takes them and SMI_CMD on a
/// hardware-reduced platform, too. Of such platforms' FADTs in linuxhw/ACPI, a public collection,
/// all seven name SMI_CMD, and four PM1a_CNT_BLK. Their \_S5_ has no sleep type for PM1. Without a PM1
/// control register, PM1_CNT_LEN may be 0.
#[test]
fn finds_the_sleep_controls() {
    let qemu = controls(Some(0x604), None, None);
    assert_eq!(find(&memory(), &fadt()), Ok(qemu));
    let mut f = fadt();
    (f.pm1a_cnt_blk, f.x_pm1a_cnt_blk) = (0x404, reg(SYSTEM_IO, 0));
    (f.pm1b_cnt_blk, f.smi_cmd, f.s4bios_req) = (0x408, 0xb2, 0xf2);
    let smi = Smi {
        port: 0xb2,
        s4bios: 0xf2,
    };
    let legacy = controls(Some(0x404), Some(0x408), Some(smi));
    assert_eq!(find(&memory(), &f), Ok(legacy));
    f.flags = HW_REDUCED_ACPI;
    let reduced = |c: Controls| Controls { s5: None, ..c };
    assert_eq!(find(&memory(), &f), Ok(reduced(legacy)));
    (f.pm1a_cnt_blk, f.pm1b_cnt_blk, f.pm1_cnt_len) = (0, 0, 0);
    assert_eq!(
        find(&memory(), &f),
        Ok(reduced(controls(None, None, Some(smi))))
    );
    let extended = reg(SYSTEM_IO, 0x404);
    (f.x_pm1a_cnt_blk, f.pm1_cnt_len, f.smi_cmd) = (extended, 2, 0);
    let extended = reduced(controls(Some(0x404), None, None));
    assert_eq!(find(&memory(), &f), Ok(extended));
}

/// A sleep control register that is the first or second byte of PM1a's control register changes
/// nothing: the port policy polices that byte. In linuxhw/ACPI's 662 dumps, 142 FADTs of platforms
/// that aren't hardware-reduced name one: 111 PM1a's first byte, to be accessed as a doubleword, and
/// 31 its second, as a byte or as a doubleword. hv refuses any other one, those in PM1b's control
/// register among them, where the policy lets PM1b's sleep type for S5 through instead (here 5, not
/// 7).
#[test]
fn takes_a_sleep_control_register_in_pm1as_control_register() {
    let at = |address| GenericAddress {
        space_id: SYSTEM_IO,
        bit_width: 8,
        bit_offset: 0,
        access_size: 1,
        address,
    };
    let mut f = fadt();
    f.pm1b_cnt_blk = 0x804;
    let taken = controls(Some(0x604), Some(0x804), None);
    for address in [0x604, 0x605] {
        for access_size in [1, 3] {
            f.sleep_control_reg = Some(GenericAddress {
                access_size,
                ..at(address)
            });
            assert_eq!(find(&memory(), &f), Ok(taken), "{address:#x}");
        }
    }
    let wide = GenericAddress {
        bit_width: 16,
        ..at(0x604)
    };
    let shifted = GenericAddress {
        bit_offset: 5,
        ..at(0x604)
    };
    let mapped = GenericAddress {
        space_id: SYSTEM_MEMORY,
        ..at(0x605)
    };
    let mut refused = |flags, reg: GenericAddress| {
        (f.flags, f.sleep_control_reg) = (flags, Some(reg));
        let refusal = Refusal::SleepControl {
            address: reg.address,
            space: reg.space_id,
        };
        assert_eq!(find(&memory(), &f), Err(refusal), "{reg:?}");
    };
    for address in [0x603, 0x606, 0x1_0604, 0x804, 0x805] {
        refused(0, at(address));
    }
    for reg in [wide, shifted, mapped] {
        refused(0, reg);
    }
    // The four hardware-reduced FADTs there that name a PM1 control register have it in its second
    // byte.
    refused(HW_REDUCED_ACPI, at(0x605));
    // The second byte of a PM1a control register at the last port isn't at a port.
    (f.flags, f.pm1a_cnt_blk, f.x_pm1a_cnt_blk) = (0, 0xffff, None);
    f.sleep_control_reg = Some(at(0xffff));
    let last = controls(Some(0xffff), Some(0x804), None);
    assert_eq!(find(&memory(), &f), Ok(last));
    f.sleep_control_reg = Some(at(0x1_0000));
    let past = Refusal::SleepControl {
        address: 0x1_0000,
        space: SYSTEM_IO,
    };
    assert_eq!(find(&memory(), &f), Err(past));
}

/// hv refuses each register that the root's port policy couldn't police, the first one in `find`'s
/// order, and logs why.
#[test]
fn refuses_registers_that_the_port_policy_cant_police() {
    type Change<'a> = &'a dyn Fn(&mut Fadt);
    let memory_reg = reg(SYSTEM_MEMORY, 0xfed0_0000);
    let at_bit_8 = reg(SYSTEM_IO, 0x1004).map(|r| GenericAddress { bit_offset: 8, ..r });
    let (a, b) = (Block::Pm1a, Block::Pm1b);
    let refusals: [(Change, Refusal, &str); 9] = [
        (
            &|f| (f.sleep_control_reg, f.flags) = (memory_reg, HW_REDUCED_ACPI),
            Refusal::SleepControl {
                address: 0xfed0_0000,
                space: SYSTEM_MEMORY,
            },
            "the FADT's SLEEP_CONTROL_REG, at 0xfed00000 in address space 0, is a sleep register \
             that hv doesn't police",
        ),
        (
            &|f| (f.x_pm1a_cnt_blk, f.smi_cmd) = (memory_reg, 0x1_00b2),
            Refusal::Space {
                block: a,
                address: 0xfed0_0000,
                space: SYSTEM_MEMORY,
            },
            "the FADT's X_PM1a_CNT_BLK, at 0xfed00000 in address space 0, is a sleep register \
             that hv doesn't police",
        ),
        (
            &|f| f.x_pm1b_cnt_blk = at_bit_8,
            Refusal::Offset {
                block: b,
                port: 0x1004,
                bit: 8,
            },
            "the FADT's X_PM1b_CNT_BLK, at port 0x1004, starts at bit 8, a sleep register that \
             hv doesn't police",
        ),
        (
            &|f| f.x_pm1a_cnt_blk = reg(SYSTEM_IO, 0x804),
            Refusal::Differ {
                block: a,
                legacy: 0x604,
                port: 0x804,
            },
            "the FADT's PM1a_CNT_BLK, 0x604, and X_PM1a_CNT_BLK, 0x804, name different registers",
        ),
        (
            &|f| {
                (f.pm1b_cnt_blk, f.x_pm1b_cnt_blk) = (0x1_0804, reg(SYSTEM_IO, 0x804));
                f.flags = HW_REDUCED_ACPI
            },
            Refusal::Differ {
                block: b,
                legacy: 0x1_0804,
                port: 0x804,
            },
            "the FADT's PM1b_CNT_BLK, 0x10804, and X_PM1b_CNT_BLK, 0x804, name different registers",
        ),
        (
            &|f| (f.pm1a_cnt_blk, f.x_pm1a_cnt_blk) = (0, reg(SYSTEM_IO, 0x1_0000)),
            Refusal::Port {
                block: a,
                extended: true,
                port: 0x1_0000,
            },
            "the FADT's X_PM1a_CNT_BLK, 0x10000, isn't an I/O port",
        ),
        (
            &|f| f.pm1b_cnt_blk = 0x1_0004,
            Refusal::Port {
                block: b,
                extended: false,
                port: 0x1_0004,
            },
            "the FADT's PM1b_CNT_BLK, 0x10004, isn't an I/O port",
        ),
        (
            &|f| f.pm1_cnt_len = 1,
            Refusal::Length(1),
            "PM1_CNT_LEN is 1",
        ),
        (
            &|f| f.smi_cmd = 0x1_00b2,
            Refusal::SmiCmd(0x1_00b2),
            "the FADT's SMI_CMD, 0x100b2, isn't an I/O port",
        ),
    ];
    for (change, refusal, why) in refusals {
        let mut f = fadt();
        change(&mut f);
        assert_eq!(find(&memory(), &f), Err(refusal));
        assert_eq!(refusal.to_string(), format!("hv refuses to start: {why}"));
    }
}

/// \_S5_ comes from X_DSDT, or from DSDT where X_DSDT is 0, and only from a valid DSDT.
#[test]
fn the_soft_off_types_come_from_a_valid_dsdt() {
    let mut f = fadt();
    f.dsdt = 0x1000;
    assert_eq!(soft_off(&memory(), &f), Some((7, 5)));
    (f.dsdt, f.x_dsdt) = (DSDT_AT as u32, Some(0));
    assert_eq!(soft_off(&memory(), &f), Some((7, 5)));
    f.dsdt = 0x1000;
    assert_eq!(soft_off(&memory(), &f), None);
    let mut dsdt = table(b"DSDT", 2, &S5_AML);
    dsdt[9] = dsdt[9].wrapping_add(1);
    assert_eq!(soft_off(&Memory(vec![(DSDT_AT, dsdt)]), &fadt()), None);
}
