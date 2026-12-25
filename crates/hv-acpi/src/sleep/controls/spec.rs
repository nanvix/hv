// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The sleep controls that the FADT names (ACPI 6.5 §5.2.9, Table 5.9).

use super::super::S5;
use super::super::spec::s5;
use super::*;
use crate::sdt::spec::{has_table, table_at};

verus! {

/// `pm1` is the register that the FADT names for one of its PM1 control blocks, `len` bytes long
/// (PM1_CNT_LEN), and none only where the FADT names none. The FADT has two fields for it, each of
/// which names a register if its address isn't 0: the legacy one, `legacy` (PM1x_CNT_BLK), an I/O
/// port, and the extended one, `extended` (X_PM1x_CNT_BLK), in any address space. `pm1` is each
/// one's register, so where both name one, it's the same.
pub open spec fn names(
    legacy: u32,
    extended: Option<GenericAddress>,
    len: u8,
    pm1: Option<Pm1>,
) -> bool {
    &&& legacy != 0 ==> is_at(pm1, legacy as u64, len)
    &&& extended matches Some(reg) ==> reg.address != 0 ==> reg.space_id == SYSTEM_IO
        && reg.bit_offset == 0 && is_at(pm1, reg.address, len)
    &&& pm1 is Some ==> legacy != 0 || (extended matches Some(reg) && reg.address != 0)
}

/// `pm1` is the register of `len` bytes at I/O port `port`.
pub open spec fn is_at(pm1: Option<Pm1>, port: u64, len: u8) -> bool {
    port <= 0xffff && pm1 == Some(Pm1 { port: port as u16, len })
}

/// The root's port policy, given the sleep controls `c`, polices the FADT's sleep control register
/// `reg` (SLEEP_CONTROL_REG, ACPI 6.5 §4.8.3.7), if the FADT names one (its address isn't 0): it's
/// the first or second byte of PM1a's control register. The policy lets S5's sleep type for PM1a
/// through there, \_S5_'s first value, which is the sleep control register's, too. PM1b has a value
/// of its own (§7.4.2, Table 7.11).
pub open spec fn polices(c: Controls, reg: Option<GenericAddress>) -> bool {
    reg matches Some(reg) ==> reg.address != 0 ==> holds(c.pm1a, reg)
}

/// `reg` is the first or second byte of `pm1`: 8 bits wide, from bit 0 of that I/O port.
pub open spec fn holds(pm1: Option<Pm1>, reg: GenericAddress) -> bool {
    &&& reg.space_id == SYSTEM_IO && reg.bit_width == 8 && reg.bit_offset == 0
    &&& reg.address <= 0xffff
    &&& pm1 matches Some(b) && (reg.address == b.port || reg.address == b.port + 1)
}

/// \_S5_'s sleep types for PM1a and PM1b, from the valid DSDT that `fadt` points at in `mem`, at
/// X_DSDT if it isn't 0 and at DSDT otherwise, if there's one and `s5` decodes its \_S5_. There are
/// none on a hardware-reduced platform: \_S5_'s first value is the sleep control register's there,
/// and the second is nothing's (ACPI 6.5 §7.4.2, Table 7.11).
pub open spec fn soft_off<M: AcpiMemory>(mem: &M, fadt: Fadt) -> Option<(u8, u8)> {
    let address = match fadt.x_dsdt {
        Some(x_dsdt) if x_dsdt != 0 => x_dsdt,
        _ => fadt.dsdt as u64,
    };
    match mem.spec_bytes_at(address) {
        Some(bytes) if fadt.flags & HW_REDUCED_ACPI == 0 && address != 0 && has_table(
            bytes,
            DSDT_SIGNATURE@,
            HEADER_LEN as int,
        ) => {
            let table = table_at(bytes)->0;
            match s5(table.subrange(HEADER_LEN as int, table.len() as int)) {
                S5::Types { a, b } => Some((a, b)),
                _ => None,
            }
        },
        _ => None,
    }
}

} // verus!
