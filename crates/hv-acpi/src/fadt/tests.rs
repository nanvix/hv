// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::gas::SYSTEM_IO;
use crate::sdt::HEADER_LEN;
use crate::testing::table;

fn put(body: &mut [u8], off: usize, value: &[u8]) {
    body[off - HEADER_LEN..off - HEADER_LEN + value.len()].copy_from_slice(value);
}

fn fadt(len: usize) -> Vec<u8> {
    let mut body = vec![0; len - HEADER_LEN];
    put(&mut body, 40, &0x7fb7_8000u32.to_le_bytes());
    put(&mut body, 48, &0xb2u32.to_le_bytes());
    put(&mut body, 52, &[0xf0, 0xf1, 0xf2]);
    put(&mut body, 64, &0x604u32.to_le_bytes());
    put(&mut body, 76, &0x608u32.to_le_bytes());
    put(&mut body, 89, &[2, 0, 4]);
    put(&mut body, 112, &(TMR_VAL_EXT | RESET_REG_SUP).to_le_bytes());
    if len >= 244 {
        put(&mut body, 116, &[SYSTEM_IO, 8, 0, 1]);
        put(&mut body, 120, &0xcf9u64.to_le_bytes());
        put(&mut body, 128, &[6]);
        put(&mut body, 140, &0x1_7fb7_8000u64.to_le_bytes());
        put(&mut body, 208, &[SYSTEM_IO, 32, 0, 3]);
        put(&mut body, 212, &0x608u64.to_le_bytes());
    }
    table(b"FACP", 3, &body)
}

#[test]
fn reads_the_acpi_2_fields() {
    let f = Fadt::parse(&fadt(244)).unwrap();
    assert_eq!(f.dsdt, 0x7fb7_8000);
    // ACPI_ENABLE and ACPI_DISABLE sit between SMI_CMD and S4BIOS_REQ.
    assert_eq!((f.smi_cmd, f.s4bios_req), (0xb2, 0xf2));
    assert_eq!((f.pm1a_cnt_blk, f.pm_tmr_blk), (0x604, 0x608));
    assert_eq!((f.pm1_cnt_len, f.pm_tmr_len), (2, 4));
    assert_eq!(f.flags, TMR_VAL_EXT | RESET_REG_SUP);
    let reset = GenericAddress {
        space_id: SYSTEM_IO,
        bit_width: 8,
        bit_offset: 0,
        access_size: 1,
        address: 0xcf9,
    };
    assert_eq!((f.reset_reg, f.reset_value), (Some(reset), Some(6)));
    assert_eq!(f.x_dsdt, Some(0x1_7fb7_8000));
    assert_eq!(f.x_pm_tmr_blk.map(|g| g.address), Some(0x608));
    assert_eq!((f.sleep_control_reg, f.sleep_status_reg), (None, None));
}

#[test]
fn an_acpi_1_fadt_has_no_extended_fields() {
    let f = Fadt::parse(&fadt(MIN_LEN)).unwrap();
    assert_eq!((f.reset_reg, f.reset_value, f.x_dsdt), (None, None, None));
}

#[test]
fn reads_the_reset_register_only_with_its_value() {
    for len in [128, 129] {
        let mut body = vec![0; len - HEADER_LEN];
        put(&mut body, 116, &[SYSTEM_IO, 8, 0, 1]);
        put(&mut body, 120, &0xcf9u64.to_le_bytes());
        if len > 128 {
            put(&mut body, 128, &[6]);
        }
        let f = Fadt::parse(&table(b"FACP", 3, &body)).unwrap();
        let present = len > 128;
        assert_eq!(
            (f.reset_reg.is_some(), f.reset_value.is_some()),
            (present, present)
        );
    }
}

#[test]
fn rejects_a_fadt_shorter_than_acpi_1() {
    assert_eq!(
        Fadt::parse(&table(b"FACP", 1, &[0; 79])),
        Err(Error::Length)
    );
}

/// The PM timer of `fadt(244)` changed by `change`, as its port and whether it counts 32 bits.
fn timer_of(change: impl FnOnce(&mut Fadt)) -> Option<(u16, bool)> {
    let mut f = Fadt::parse(&fadt(244)).unwrap();
    change(&mut f);
    f.pm_timer().map(|timer| (timer.port, timer.extended))
}

/// The PM timer that hv calibrates the TSC against: X_PM_TMR_BLK where its address isn't 0, in I/O
/// space only, else PM_TMR_BLK if PM_TMR_LEN is 4, at a port from 1 to FFFFh, and none on a
/// hardware-reduced platform.
#[test]
fn finds_the_pm_timer_as_hv_reads_it() {
    let x = Fadt::parse(&fadt(244)).unwrap().x_pm_tmr_blk.unwrap();
    let x_at = |address| Some(GenericAddress { address, ..x });
    assert_eq!(timer_of(|_| {}), Some((0x608, true)));
    assert_eq!(
        timer_of(|f| f.x_pm_tmr_blk = x_at(0x408)),
        Some((0x408, true))
    );
    assert_eq!(timer_of(|f| f.x_pm_tmr_blk = x_at(0)), Some((0x608, true)));
    assert_eq!(timer_of(|f| f.x_pm_tmr_blk = x_at(0x1_0000)), None);
    assert_eq!(
        timer_of(|f| f.x_pm_tmr_blk = Some(GenericAddress { space_id: 0, ..x })),
        None
    );
    assert_eq!(
        timer_of(|f| (f.x_pm_tmr_blk, f.pm_tmr_len) = (None, 3)),
        None
    );
    assert_eq!(
        timer_of(|f| (f.x_pm_tmr_blk, f.pm_tmr_blk) = (None, 0)),
        None
    );
    assert_eq!(timer_of(|f| f.flags |= HW_REDUCED_ACPI), None);
    assert_eq!(timer_of(|f| f.flags = 0), Some((0x608, false)));
}
