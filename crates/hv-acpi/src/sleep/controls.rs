// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How the OS requests a sleep state, as the FADT says: the PM1 control registers, the SMI
//! command port with the firmware's S4BIOS request, and the soft-off state's sleep types from the
//! DSDT. The root's port policy polices each of them (docs/architecture/root-partition.md): the
//! root may enter no sleep state but S5, since the platform would resume without hv. So `find`
//! refuses a FADT that names a sleep register that the policy can't police: a PM1 control register
//! outside I/O space, past its first port's bit 0, or shorter than ACPI allows; a PM1 control
//! register or SMI command port past port FFFFh, which names no I/O port; two registers for one PM1
//! control block; or a sleep control register, unless it's the first or second byte of PM1a's
//! control register, where the policy polices it too, on a platform that isn't hardware-reduced.
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use core::fmt;

use super::{S5, s5};
use crate::fadt::{Fadt, HW_REDUCED_ACPI};
use crate::gas::{GenericAddress, SYSTEM_IO};
use crate::root_view::AcpiMemory;
use crate::root_view::fadt::DSDT_SIGNATURE;
use crate::sdt::{self, HEADER_LEN};
use vstd::prelude::*;

verus! {

/// A PM1 control register in I/O space, at ports `port..port + len`: the FADT's X_PM1x_CNT_BLK
/// or PM1x_CNT_BLK, and its PM1_CNT_LEN.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pm1 {
    pub port: u16,
    pub len: u8,
}

/// The SMI command port, `port` (the FADT's SMI_CMD), and the value `s4bios` that, written to it,
/// asks the firmware to enter S4BIOS (the FADT's S4BIOS_REQ).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Smi {
    pub port: u16,
    pub s4bios: u8,
}

/// How the OS requests a sleep state on a platform whose FADT `find` accepts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Controls {
    /// The PM1a and PM1b control registers, where the FADT names them.
    pub pm1a: Option<Pm1>,
    pub pm1b: Option<Pm1>,
    /// The SMI command port, where the FADT names one.
    pub smi: Option<Smi>,
    /// \_S5_'s sleep types for PM1a and PM1b (`soft_off`).
    pub s5: Option<(u8, u8)>,
}

/// One of the FADT's PM1 control blocks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Block {
    Pm1a,
    Pm1b,
}

/// Why hv refuses to start: the FADT names a sleep register that the root's port policy can't
/// police, or two for one PM1 control block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// SLEEP_CONTROL_REG names a register, at `address` in address space `space`, on a
    /// hardware-reduced platform, or elsewhere than in the first two bytes of PM1a's control
    /// register.
    SleepControl { address: u64, space: u8 },
    /// The block's X_PM1x_CNT_BLK names a register outside I/O space.
    Space { block: Block, address: u64, space: u8 },
    /// The block's X_PM1x_CNT_BLK names a register that starts at bit `bit` of port `port`, whose
    /// byte that holds SLP_EN the policy couldn't tell.
    Offset { block: Block, port: u64, bit: u8 },
    /// The block's two fields name different registers: PM1x_CNT_BLK gives port `legacy`, and
    /// X_PM1x_CNT_BLK port `port`.
    Differ { block: Block, legacy: u32, port: u64 },
    /// The block's port, from X_PM1x_CNT_BLK if `extended` and from PM1x_CNT_BLK otherwise, is
    /// past FFFFh.
    Port { block: Block, extended: bool, port: u64 },
    /// PM1_CNT_LEN is below 2, too short for the byte that holds SLP_EN.
    Length(u8),
    /// SMI_CMD is past FFFFh.
    SmiCmd(u32),
}

/// The register of a field that the FADT is too short to hold: none, as for a field whose address
/// is 0.
const ABSENT: GenericAddress = GenericAddress {
    space_id: 0,
    bit_width: 0,
    bit_offset: 0,
    access_size: 0,
    address: 0,
};

/// The sleep controls that `fadt` names, with \_S5_'s sleep types from its DSDT in `mem`. Refuses
/// the first register that the root's port policy can't police, in this order: on a
/// hardware-reduced platform, the sleep control register, wherever it is; PM1a's; PM1b's; a PM1
/// register of a PM1_CNT_LEN below 2, without the second byte that holds SLP_EN; on any other
/// platform, the sleep control register; and SMI_CMD. What it accepts is what hv-partition's proof
/// that the root's intercepts confine it (T3) takes of the platform.
///
/// ACPI has only hardware-reduced platforms use the sleep control register (§4.8.3.7), but many
/// others' FADTs name one, in PM1a's own ports: of 662 machines' in linuxhw/ACPI, a public
/// collection, 142 do, 111 in PM1a's first byte and 31 in its second. The policy polices either
/// byte as a sleep control register, too, with PM1a's sleep type for S5, which is also the sleep
/// control register's (`spec::polices`). A hardware-reduced platform's is its only way to S5, and
/// the policy has no sleep type to let through there (`soft_off`), so `find` refuses it.
///
/// It takes every register that the FADT names, since a root can write to each. ACPI has OSPM
/// ignore some of the fields (ACPI 6.5 §5.2.9): a PM1 control block's legacy one where the extended
/// one names a register, and, on a hardware-reduced platform, those of every PM1 control block and
/// SMI_CMD, which such a platform isn't supposed to have (§4.1), but which real ones' FADTs name.
/// The policy lets no sleep request through PM1 there, since \_S5_ has no sleep type for it. Where a
/// block's two fields name different registers, `find` refuses, since hv can't tell which one is
/// right.
pub fn find<M: AcpiMemory>(mem: &M, fadt: &Fadt) -> (r: Result<Controls, Refusal>)
    ensures
        r matches Ok(c) ==> {
            &&& spec::polices(c, fadt.sleep_control_reg)
            &&& fadt.flags & HW_REDUCED_ACPI != 0 ==> (fadt.sleep_control_reg matches Some(g)
                ==> g.address == 0)
            &&& spec::names(fadt.pm1a_cnt_blk, fadt.x_pm1a_cnt_blk, fadt.pm1_cnt_len, c.pm1a)
            &&& spec::names(fadt.pm1b_cnt_blk, fadt.x_pm1b_cnt_blk, fadt.pm1_cnt_len, c.pm1b)
            &&& c.pm1a is Some || c.pm1b is Some ==> fadt.pm1_cnt_len >= 2
            &&& fadt.smi_cmd <= 0xffff
            &&& c.smi == if fadt.smi_cmd != 0 {
                Some(Smi { port: fadt.smi_cmd as u16, s4bios: fadt.s4bios_req })
            } else {
                None
            }
            &&& c.s5 == spec::soft_off(mem, *fadt)
        },
{
    let control = fadt.sleep_control_reg.unwrap_or(ABSENT);
    let unpoliced = Refusal::SleepControl { address: control.address, space: control.space_id };
    if fadt.flags & HW_REDUCED_ACPI != 0 && control.address != 0 {
        return Err(unpoliced);
    }
    let pm1a = pm1(Block::Pm1a, fadt.pm1a_cnt_blk, fadt.x_pm1a_cnt_blk, fadt.pm1_cnt_len)?;
    let pm1b = pm1(Block::Pm1b, fadt.pm1b_cnt_blk, fadt.x_pm1b_cnt_blk, fadt.pm1_cnt_len)?;
    if (pm1a.is_some() || pm1b.is_some()) && fadt.pm1_cnt_len < 2 {
        return Err(Refusal::Length(fadt.pm1_cnt_len));
    }
    if control.address != 0 && !holds(pm1a, control) {
        return Err(unpoliced);
    }
    if fadt.smi_cmd > 0xffff {
        return Err(Refusal::SmiCmd(fadt.smi_cmd));
    }
    let smi = if fadt.smi_cmd != 0 {
        Some(Smi { port: fadt.smi_cmd as u16, s4bios: fadt.s4bios_req })
    } else {
        None
    };
    Ok(Controls { pm1a, pm1b, smi, s5: soft_off(mem, fadt) })
}

/// The block's PM1 control register of `len` bytes, at the I/O port that its legacy field,
/// `legacy`, and its extended one, `extended`, give: none if neither names one. Refuses two that
/// differ.
fn pm1(block: Block, legacy: u32, extended: Option<GenericAddress>, len: u8) -> (r: Result<
    Option<Pm1>,
    Refusal,
>)
    ensures
        r matches Ok(pm1) ==> spec::names(legacy, extended, len, pm1),
{
    let reg = extended.unwrap_or(ABSENT);
    let (port, wide) = if reg.address != 0 {
        if reg.space_id != SYSTEM_IO {
            return Err(Refusal::Space { block, address: reg.address, space: reg.space_id });
        }
        if reg.bit_offset != 0 {
            return Err(Refusal::Offset { block, port: reg.address, bit: reg.bit_offset });
        }
        if legacy != 0 && legacy as u64 != reg.address {
            return Err(Refusal::Differ { block, legacy, port: reg.address });
        }
        (reg.address, true)
    } else {
        (legacy as u64, false)
    };
    if port == 0 {
        Ok(None)
    } else if port > 0xffff {
        Err(Refusal::Port { block, extended: wide, port })
    } else {
        Ok(Some(Pm1 { port: port as u16, len }))
    }
}

/// Whether the sleep control register `reg` is the first or second byte of `pm1`: 8 bits wide, from
/// bit 0 of that I/O port. The second byte of a register at FFFFh isn't at a port.
fn holds(pm1: Option<Pm1>, reg: GenericAddress) -> (r: bool)
    ensures
        r == spec::holds(pm1, reg),
{
    match pm1 {
        Some(b) => {
            let first = b.port as u64;
            reg.space_id == SYSTEM_IO && reg.bit_width == 8 && reg.bit_offset == 0 && reg.address
                <= 0xffff && (reg.address == first || reg.address == first + 1)
        },
        None => false,
    }
}

/// \_S5_'s sleep types for PM1a and PM1b, from the DSDT that `fadt` points at in `mem`: at
/// X_DSDT if it's nonzero, as OSPM prefers it, and at DSDT otherwise. `None` if no valid DSDT lies
/// there, if its \_S5_ isn't one that `s5` decodes, or on a hardware-reduced platform, whose \_S5_
/// has the sleep control register's type instead (ACPI 6.5 §7.4.2, Table 7.11): then the root's port
/// policy drops every sleep request.
pub fn soft_off<M: AcpiMemory>(mem: &M, fadt: &Fadt) -> (r: Option<(u8, u8)>)
    ensures
        r == spec::soft_off(mem, *fadt),
{
    if fadt.flags & HW_REDUCED_ACPI != 0 {
        return None;
    }
    let x_dsdt = fadt.x_dsdt.unwrap_or(0);
    let address = if x_dsdt != 0 {
        x_dsdt
    } else {
        fadt.dsdt as u64
    };
    if address == 0 {
        return None;
    }
    let bytes = mem.bytes_at(address)?;
    let table = match sdt::validate(bytes, DSDT_SIGNATURE, HEADER_LEN) {
        Ok(table) => table,
        Err(_) => return None,
    };
    match s5(&table[HEADER_LEN..table.len()]) {
        S5::Types { a, b } => Some((a, b)),
        _ => None,
    }
}

/// The line that hv logs when it refuses to start, for hv's log and for the bare-metal probe's
/// predictions, which must match it. Verus has no model of `core::fmt`, so it skips this
/// (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = |block: &Block|
            match block {
                Block::Pm1a => "PM1a_CNT_BLK",
                Block::Pm1b => "PM1b_CNT_BLK",
            };
        f.write_str("hv refuses to start: ")?;
        match self {
            Refusal::SleepControl {
                address,
                space,
            } => write!(
                f,
                "the FADT's SLEEP_CONTROL_REG, at {address:#x} in address space {space}, is a sleep \
                 register that hv doesn't police"
            ),
            Refusal::Space {
                block,
                address,
                space,
            } => write!(
                f,
                "the FADT's X_{}, at {address:#x} in address space {space}, is a sleep register \
                 that hv doesn't police",
                name(block)
            ),
            Refusal::Offset {
                block,
                port,
                bit,
            } => write!(
                f,
                "the FADT's X_{}, at port {port:#x}, starts at bit {bit}, a sleep register that hv \
                 doesn't police",
                name(block)
            ),
            Refusal::Differ {
                block,
                legacy,
                port,
            } => write!(
                f,
                "the FADT's {0}, {legacy:#x}, and X_{0}, {port:#x}, name different registers",
                name(block)
            ),
            Refusal::Port {
                block,
                extended,
                port,
            } => write!(
                f,
                "the FADT's {}{}, {port:#x}, isn't an I/O port",
                if *extended { "X_" } else { "" },
                name(block)
            ),
            Refusal::Length(len) => write!(f, "PM1_CNT_LEN is {len}"),
            Refusal::SmiCmd(port) => write!(f, "the FADT's SMI_CMD, {port:#x}, isn't an I/O port"),
        }
    }
}

} // verus!
