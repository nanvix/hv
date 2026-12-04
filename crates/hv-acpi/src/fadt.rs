// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The Fixed ACPI Description Table (ACPI 6.5 §5.2.9): the power-management registers, the reset
//! register, and the DSDT and FACS addresses.
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::Error;
use crate::bytes::{read_u32, read_u64};
use crate::gas::{GAS_LEN, GenericAddress, read_gas};
use crate::sdt::{self, SdtHeader};
use vstd::prelude::*;

verus! {

pub const SIGNATURE: [u8; 4] = *b"FACP";

/// The size of the ACPI 1.0 FADT, which ends with `Flags`. Later fields are optional.
pub const MIN_LEN: usize = 116;

/// `Flags`: the PM timer counts 32 bits rather than 24.
pub const TMR_VAL_EXT: u32 = 1 << 8;

/// `Flags`: `reset_reg` resets the platform.
pub const RESET_REG_SUP: u32 = 1 << 10;

/// `Flags`: the platform implements the hardware-reduced ACPI model.
pub const HW_REDUCED_ACPI: u32 = 1 << 20;

/// The FADT fields that hv uses. The fields past `flags` are `None` when the table is too short
/// to hold them, and `reset_reg` and `reset_value` come only as a pair: a table that ends between
/// them has neither.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fadt {
    pub header: SdtHeader,
    /// `FIRMWARE_CTRL`: the 32-bit FACS address.
    pub firmware_ctrl: u32,
    pub dsdt: u32,
    /// `SMI_CMD`: the I/O port of the SMI command port, or 0 if there is none.
    pub smi_cmd: u32,
    /// `S4BIOS_REQ`: the value that, written to `SMI_CMD`, asks the firmware to enter S4BIOS.
    pub s4bios_req: u8,
    pub pm1a_cnt_blk: u32,
    pub pm1b_cnt_blk: u32,
    pub pm_tmr_blk: u32,
    pub pm1_cnt_len: u8,
    pub pm_tmr_len: u8,
    pub flags: u32,
    pub reset_reg: Option<GenericAddress>,
    pub reset_value: Option<u8>,
    pub x_firmware_ctrl: Option<u64>,
    pub x_dsdt: Option<u64>,
    pub x_pm1a_cnt_blk: Option<GenericAddress>,
    pub x_pm1b_cnt_blk: Option<GenericAddress>,
    pub x_pm_tmr_blk: Option<GenericAddress>,
    pub sleep_control_reg: Option<GenericAddress>,
    pub sleep_status_reg: Option<GenericAddress>,
}

fn gas_at(t: &[u8], off: usize) -> (r: Option<GenericAddress>)
    ensures
        r == spec::gas_at(t@, off as int),
{
    if off <= t.len() && t.len() - off >= GAS_LEN {
        Some(read_gas(t, off))
    } else {
        None
    }
}

fn u64_at(t: &[u8], off: usize) -> (r: Option<u64>)
    ensures
        r == spec::u64_at(t@, off as int),
{
    if off <= t.len() && t.len() - off >= 8 {
        Some(read_u64(t, off))
    } else {
        None
    }
}

impl Fadt {
    pub fn parse(bytes: &[u8]) -> (r: Result<Fadt, Error>)
        ensures
            r is Ok <==> sdt::spec::has_table(bytes@, SIGNATURE@, MIN_LEN as int),
            r matches Ok(f) ==> sdt::spec::table_at(bytes@) matches Some(t) && f == spec::spec_fadt(
                t,
            ),
    {
        let t = sdt::validate(bytes, SIGNATURE, MIN_LEN)?;
        Ok(
            Fadt {
                header: sdt::header(t),
                firmware_ctrl: read_u32(t, 36),
                dsdt: read_u32(t, 40),
                smi_cmd: read_u32(t, 48),
                s4bios_req: t[54],
                pm1a_cnt_blk: read_u32(t, 64),
                pm1b_cnt_blk: read_u32(t, 68),
                pm_tmr_blk: read_u32(t, 76),
                pm1_cnt_len: t[89],
                pm_tmr_len: t[91],
                flags: read_u32(t, 112),
                reset_reg: if t.len() > 128 {
                    Some(read_gas(t, 116))
                } else {
                    None
                },
                reset_value: if t.len() > 128 {
                    Some(t[128])
                } else {
                    None
                },
                x_firmware_ctrl: u64_at(t, 132),
                x_dsdt: u64_at(t, 140),
                x_pm1a_cnt_blk: gas_at(t, 172),
                x_pm1b_cnt_blk: gas_at(t, 184),
                x_pm_tmr_blk: gas_at(t, 208),
                sleep_control_reg: gas_at(t, 244),
                sleep_status_reg: gas_at(t, 256),
            },
        )
    }
}

} // verus!
