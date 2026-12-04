// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

/// Whether an access of `size` bytes at `port` touches one of the `len` ports from `first`.
pub open spec fn overlaps(port: int, size: int, first: int, len: int) -> bool {
    port < first + len && first < port + size
}

/// Whether an access of `size` bytes at `port` touches the UART at base port `console`.
pub open spec fn in_uart(console: Option<u16>, port: int, size: int) -> bool {
    console matches Some(base) && overlaps(port, size, base as int, UART_LEN as int)
}

/// Whether an access of `size` bytes at `port` touches PM1 control register `pm1`.
pub open spec fn in_pm1(pm1: Option<Pm1>, port: int, size: int) -> bool {
    pm1 matches Some(b) && overlaps(port, size, b.port as int, b.len as int)
}

/// Whether an access of `size` bytes at `port` touches the SMI command port `smi`.
pub open spec fn in_smi(smi: Option<Smi>, port: int, size: int) -> bool {
    smi matches Some(s) && overlaps(port, size, s.port as int, 1)
}

/// The root's accesses to `port` that exit: the UART of hv's serial console, the PM1 control
/// registers, and the SMI command port.
pub open spec fn exits(port: u16, c: Config) -> bool {
    ||| in_uart(c.console, port as int, 1)
    ||| in_pm1(c.pm1a, port as int, 1)
    ||| in_pm1(c.pm1b, port as int, 1)
    ||| in_smi(c.smi, port as int, 1)
}

/// Byte `i` of `value`.
pub open spec fn byte(value: u32, i: int) -> u32 {
    (value >> ((i * 8) as u32)) & 0xff
}

/// Whether the write of `value`, `size` bytes at `port`, to PM1 control register `pm1` requests a
/// sleep state other than `allowed`: it writes the register's second byte, with SLP_EN set and
/// another SLP_TYP (ACPI 6.5 §4.8.3.2.1).
pub open spec fn refused(
    pm1: Option<Pm1>,
    allowed: Option<u8>,
    port: int,
    size: int,
    value: u32,
) -> bool {
    pm1 matches Some(b) && {
        let control = b.port as int + 1;
        &&& b.len >= 2 && port <= control < port + size
        &&& byte(value, control - port) & SLP_EN != 0
        &&& !(allowed matches Some(t) && (byte(value, control - port) >> SLP_TYP_SHIFT) & 0x7
            == t as u32)
    }
}

/// Whether the write of `value`, `size` bytes at `port`, writes the S4BIOS request to the SMI
/// command port `smi`: the byte that it writes to the port is S4BIOS_REQ (ACPI 6.5 §5.2.9).
pub open spec fn s4bios(smi: Option<Smi>, port: int, size: int, value: u32) -> bool {
    smi matches Some(s) && {
        &&& port <= s.port as int && (s.port as int) < port + size
        &&& byte(value, s.port as int - port) == s.s4bios as u32
    }
}

/// All ones in an access of `size` bytes.
pub open spec fn ones(size: u32) -> u32
    recommends
        size == 1 || size == 2 || size == 4,
{
    if size == 1 {
        0xff
    } else if size == 2 {
        0xffff
    } else {
        0xffff_ffff
    }
}

/// What hv does with the root's access of `size` bytes at `port`, an IN if `write` is `None` and
/// an OUT of `write` otherwise, which exits. An access that wraps past port FFFFh raises #GP:
/// every filter intercepts it, and the ports that it reaches from 0 again could be ones that hv
/// owns or polices. Otherwise, an access that touches the UART of hv's serial console reads all
/// ones or is dropped; a write to a PM1 control register that requests a sleep state other than S5
/// is dropped, as is a write of the S4BIOS request to the SMI command port; hv performs any other
/// access as the root issued it. String I/O to the console's UART, a PM1 control register, or the
/// SMI command port raises #GP too, since hv doesn't emulate INS and OUTS.
pub open spec fn handle(
    port: u16,
    size: u32,
    write: Option<u32>,
    string: bool,
    c: Config,
) -> Outcome
    recommends
        size == 1 || size == 2 || size == 4,
{
    let (typa, typb) = match c.s5 {
        Some(s5) => (Some(s5.0), Some(s5.1)),
        None => (None, None),
    };
    if port as int + size as int > PORTS as int {
        Outcome::Gp
    } else if in_uart(c.console, port as int, size as int) {
        if string {
            Outcome::Gp
        } else if write is None {
            Outcome::Value(ones(size))
        } else {
            Outcome::Dropped
        }
    } else if string {
        if in_pm1(c.pm1a, port as int, size as int) || in_pm1(c.pm1b, port as int, size as int)
            || in_smi(c.smi, port as int, size as int) {
            Outcome::Gp
        } else {
            Outcome::Forward
        }
    } else if write matches Some(v) && (refused(c.pm1a, typa, port as int, size as int, v)
        || refused(c.pm1b, typb, port as int, size as int, v) || s4bios(
        c.smi,
        port as int,
        size as int,
        v,
    )) {
        Outcome::Dropped
    } else {
        Outcome::Forward
    }
}

} // verus!
