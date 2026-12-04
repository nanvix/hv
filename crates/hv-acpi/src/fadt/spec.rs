// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The FADT layout (ACPI 6.5 Table 5.9).
use super::Fadt;
use crate::bytes::spec::*;
use crate::gas::GAS_LEN;
use crate::gas::GenericAddress;
use crate::gas::spec::spec_gas;
use crate::sdt::spec::spec_header;
use vstd::prelude::*;

verus! {

/// The Generic Address Structure at `t[off]`, if the table holds it.
pub open spec fn gas_at(t: Seq<u8>, off: int) -> Option<GenericAddress> {
    if t.len() >= off + GAS_LEN {
        Some(spec_gas(t, off))
    } else {
        None
    }
}

/// The `u64` at `t[off]`, if the table holds it.
pub open spec fn u64_at(t: Seq<u8>, off: int) -> Option<u64> {
    if t.len() >= off + 8 {
        Some(spec_u64(t, off))
    } else {
        None
    }
}

pub open spec fn spec_fadt(t: Seq<u8>) -> Fadt {
    Fadt {
        header: spec_header(t),
        firmware_ctrl: spec_u32(t, 36),
        dsdt: spec_u32(t, 40),
        smi_cmd: spec_u32(t, 48),
        s4bios_req: t[54],
        pm1a_cnt_blk: spec_u32(t, 64),
        pm1b_cnt_blk: spec_u32(t, 68),
        pm_tmr_blk: spec_u32(t, 76),
        pm1_cnt_len: t[89],
        pm_tmr_len: t[91],
        flags: spec_u32(t, 112),
        reset_reg: if t.len() > 128 {
            Some(spec_gas(t, 116))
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
    }
}

} // verus!
