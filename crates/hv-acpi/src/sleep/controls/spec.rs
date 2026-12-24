// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The sleep controls that the FADT names (ACPI 6.5 §5.2.9, Table 5.9).

use super::super::S5;
use super::super::spec::s5;
use super::*;
use crate::sdt::spec::{has_table, table_at};

verus! {

/// The address that the FADT gives for one of its PM1 control blocks: the extended field's,
/// `extended` (X_PM1x_CNT_BLK), if it isn't 0, and otherwise the legacy field's, `legacy`
/// (PM1x_CNT_BLK), an I/O port. It's 0 if the FADT names no such register. Where both fields give
/// one, ACPI has OSPM ignore the legacy field, and hv leaves its register out (#3046).
pub open spec fn address(legacy: u32, extended: Option<GenericAddress>) -> u64 {
    match extended {
        Some(reg) if reg.address != 0 => reg.address,
        _ => legacy as u64,
    }
}

/// `pm1` is the register that the FADT names for one of its PM1 control blocks (`address`), `len`
/// bytes long (PM1_CNT_LEN), and none only where the FADT names none. It starts at bit 0 of an I/O
/// port.
pub open spec fn names(
    legacy: u32,
    extended: Option<GenericAddress>,
    len: u8,
    pm1: Option<Pm1>,
) -> bool {
    let port = address(legacy, extended);
    &&& port <= 0xffff
    &&& extended matches Some(reg) ==> reg.address != 0 ==> reg.space_id == SYSTEM_IO
        && reg.bit_offset == 0
    &&& pm1 == if port != 0 {
        Some(Pm1 { port: port as u16, len })
    } else {
        None
    }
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
    &&& pm1 matches Some(b) && (reg.address == b.port || reg.address == b.port + 1)
}

/// \_S5_'s sleep types for PM1a and PM1b, from the valid DSDT that `fadt` points at in `mem`, at
/// X_DSDT if it isn't 0 and at DSDT otherwise, if there's one and `s5` decodes its \_S5_.
pub open spec fn soft_off<M: AcpiMemory>(mem: &M, fadt: Fadt) -> Option<(u8, u8)> {
    let address = match fadt.x_dsdt {
        Some(x_dsdt) if x_dsdt != 0 => x_dsdt,
        _ => fadt.dsdt as u64,
    };
    match mem.spec_bytes_at(address) {
        Some(bytes) if address != 0 && has_table(bytes, DSDT_SIGNATURE@, HEADER_LEN as int) => {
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
