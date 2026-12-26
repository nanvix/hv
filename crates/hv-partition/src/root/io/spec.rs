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

/// Whether an access of `size` bytes at `port` touches a configuration port that hv polices where
/// `hidden` names any function: CONFIG_ADDRESS's first port, the one whose dword access addresses
/// configuration space, or one of CONFIG_DATA's four. The other ports of CONFIG_ADDRESS's dword,
/// CF9H (the reset register) among them, run natively alone.
pub open spec fn in_config(hidden: Seq<u16>, port: int, size: int) -> bool {
    &&& hidden.len() > 0
    &&& overlaps(port, size, CONFIG_ADDRESS as int, 1) || overlaps(
        port,
        size,
        CONFIG_DATA as int,
        4,
    )
}

/// The root's accesses to `port` that exit: the UART of hv's serial console, the PM1 control
/// registers, the SMI command port, and the configuration ports where hv hides PCI functions.
pub open spec fn exits(port: u16, c: Config) -> bool {
    ||| in_uart(c.console, port as int, 1)
    ||| in_pm1(c.pm1a, port as int, 1)
    ||| in_pm1(c.pm1b, port as int, 1)
    ||| in_smi(c.smi, port as int, 1)
    ||| in_config(c.hidden@, port as int, 1)
}

/// Byte `i` of `value`.
pub open spec fn byte(value: u32, i: int) -> u32 {
    (value >> ((i * 8) as u32)) & 0xff
}

/// Whether the write of `value`, `size` bytes at `port`, to PM1 control register `pm1` requests a
/// sleep state other than `allowed`: it writes the register's first or second byte, with SLP_EN
/// set and another SLP_TYP. The second byte holds these two (ACPI 6.5 §4.8.3.2.1). In the first
/// one, they're a sleep control register's (§4.8.3.7), whose port a FADT may give there.
pub open spec fn refused(
    pm1: Option<Pm1>,
    allowed: Option<u8>,
    port: int,
    size: int,
    value: u32,
) -> bool {
    pm1 matches Some(b) && b.len >= 2 && (asks(b.port as int, allowed, port, size, value) || asks(
        b.port as int + 1,
        allowed,
        port,
        size,
        value,
    ))
}

/// Whether the write of `value`, `size` bytes at `port`, writes the byte at port `control` with
/// SLP_EN set and a SLP_TYP other than `allowed`.
pub open spec fn asks(control: int, allowed: Option<u8>, port: int, size: int, value: u32) -> bool {
    &&& port <= control < port + size
    &&& byte(value, control - port) & SLP_EN != 0
    &&& !(allowed matches Some(t) && (byte(value, control - port) >> SLP_TYP_SHIFT) & 0x7
        == t as u32)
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
/// is dropped, as is a write of the S4BIOS request to the SMI command port; hv's glue completes an
/// access to the configuration ports that hv polices (`config`), and makes any other to the SMI
/// command port, unless it touches both, which raises #GP; and hv performs any other access as the
/// root issued it. String I/O to the console's UART, a PM1 control register, the SMI command port,
/// or a policed configuration port raises #GP too, since hv doesn't emulate INS and OUTS.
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
    let pci = in_config(c.hidden@, port as int, size as int);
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
            || in_smi(c.smi, port as int, size as int) || pci {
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
    } else if pci && in_smi(c.smi, port as int, size as int) {
        Outcome::Gp
    } else if pci {
        Outcome::Config
    } else if in_smi(c.smi, port as int, size as int) {
        Outcome::Smi
    } else {
        Outcome::Forward
    }
}

/// The function that CONFIG_ADDRESS value `address` names, by its DeviceID: its bits 23:8, the bus,
/// the device, and the function. AMD's processors may take bits 27:24 as the register number's
/// high bits (NB_CFG's EnableCf8ExtCfg), which don't change the function.
pub open spec fn function(address: u32) -> u16 {
    ((address >> 8u32) & 0xffff) as u16
}

/// What hv's glue does with an access to the configuration ports that `handle` answered with
/// `Outcome::Config`, while CONFIG_ADDRESS holds `address`: a dword at CONFIG_ADDRESS latches or
/// reads it; an access to CONFIG_DATA while `address` has its enable bit and names a function in
/// `hidden` reads all ones or is dropped; and the glue forwards any other access, after it writes
/// `address` to CONFIG_ADDRESS.
pub open spec fn config(
    address: u32,
    port: u16,
    size: u32,
    write: Option<u32>,
    hidden: Seq<u16>,
) -> PciOutcome
    recommends
        size == 1 || size == 2 || size == 4,
{
    if port == CONFIG_ADDRESS && size == 4 {
        match write {
            Some(value) => PciOutcome::Latch(value),
            None => PciOutcome::Value(address),
        }
    } else if overlaps(port as int, size as int, CONFIG_DATA as int, 4) && address & CONFIG_ENABLE
        != 0 && hidden.contains(function(address)) {
        match write {
            Some(_) => PciOutcome::Dropped,
            None => PciOutcome::Value(ones(size)),
        }
    } else {
        PciOutcome::Forward
    }
}

} // verus!
