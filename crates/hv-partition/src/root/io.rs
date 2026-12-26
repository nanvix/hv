// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's port I/O policy (docs/architecture/root-partition.md): the root drives every device
//! natively, except at the ports that hv owns or polices.
//! - The UART of hv's serial console, at whichever COM port hv.toml's `serial` puts it
//!   (docs/architecture/consoles-and-logging.md): the root finds no UART there, since reads return
//!   all ones and writes are dropped.
//! - The ACPI PM1 control registers: hv drops the root's sleep requests, except power-off (S5).
//!   Suspend (S3) and hibernation (S4) would resume the platform without hv.
//! - The SMI command port: hv drops the root's S4BIOS requests, with which the firmware would
//!   hibernate the platform itself, to resume it without hv. hv's glue makes every other access to
//!   the port, while no CPU can go on with registers that the firmware's SMI handler changed.
//! - The configuration ports, where hv hides PCI functions, the IOMMUs' on AMD platforms
//!   (docs/architecture/boot.md, "AMD-Vi first"): hv holds CONFIG_ADDRESS itself, and its glue
//!   completes every access under one lock, as `config` decides, so the hidden functions' configuration
//!   space reads all ones and drops writes.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// The ports of a UART, from its base: the 8 registers of a 16550, such as COM1's, 3F8H to 3FFH.
pub const UART_LEN: u16 = 8;

/// CONFIG_ADDRESS, the PCI configuration address register, a dword at port CF8H, and CONFIG_DATA,
/// whose 4 ports from CFCH reach the configuration space that it addresses.
pub const CONFIG_ADDRESS: u16 = 0xcf8;

pub const CONFIG_DATA: u16 = 0xcfc;

/// CONFIG_ADDRESS's enable bit: without it, an access to CONFIG_DATA is ordinary port I/O.
pub const CONFIG_ENABLE: u32 = 1 << 31;

/// A PM1 control register's SLP_TYP (bits 12:10) and SLP_EN (bit 13), in its second byte. A sleep
/// control register, which is one byte, has them at the same bits of it.
pub const SLP_TYP_SHIFT: u32 = 2;

pub const SLP_EN: u32 = 1 << 5;

/// A PM1 control register in I/O space, at ports `port..port + len` (the FADT's PM1x_CNT_BLK and
/// PM1_CNT_LEN).
#[derive(Clone, Copy, Debug)]
pub struct Pm1 {
    pub port: u16,
    pub len: u16,
}

/// The SMI command port, `port` (the FADT's SMI_CMD), and the value `s4bios` that, written to it,
/// asks the firmware to enter S4BIOS (the FADT's S4BIOS_REQ).
#[derive(Clone, Copy, Debug)]
pub struct Smi {
    pub port: u16,
    pub s4bios: u8,
}

/// What the root's I/O view depends on.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// The base port of the UART of hv's serial console, whose `UART_LEN` ports hv owns (hv.toml's
    /// `serial`: COM1, 3F8H, by default), or `None` if hv has no serial console.
    pub console: Option<u16>,
    /// The PM1a and PM1b control registers.
    pub pm1a: Option<Pm1>,
    pub pm1b: Option<Pm1>,
    /// The SLP_TYP values for PM1a and PM1b of \_S5_ in the root's DSDT, the only sleep state the
    /// root may enter. Without them, hv drops every sleep request.
    pub s5: Option<(u8, u8)>,
    /// The SMI command port, where hv drops the root's S4BIOS requests.
    pub smi: Option<Smi>,
    /// The PCI functions on segment 0 that hv hides, by DeviceID: bus in bits 15:8, device in 7:3,
    /// and function in 2:0, as CONFIG_ADDRESS's bits 23:8 hold them. Where there's any, hv polices
    /// the configuration ports.
    pub hidden: &'static [u16],
}

/// What hv does with a port access of the root that exits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// IN returns this value.
    Value(u32),
    /// OUT is dropped.
    Dropped,
    /// hv performs the access as the root issued it, within ports 0 to FFFFh. String I/O gets
    /// this only at ports that hv neither owns nor polices, where the root's filter doesn't make it
    /// exit.
    Forward,
    /// The access touches the configuration ports, which hv polices where it hides PCI functions:
    /// hv's glue completes it under the configuration lock, as `config` decides with
    /// CONFIG_ADDRESS.
    Config,
    /// The access touches the SMI command port: hv's glue makes it as the root issued it, while
    /// every other CPU that runs hv has its registers in memory, since the firmware's SMI handler
    /// may change any CPU's (T2, #3123).
    Smi,
    /// The access raises #GP: string I/O (INS and OUTS) to a port that hv owns or polices, since hv
    /// doesn't emulate string I/O; any access that wraps past FFFFh, which every filter intercepts,
    /// since the ports that it reaches from 0 again could be ones that hv polices; and one that
    /// touches both the SMI command port and the configuration ports, which no platform has so
    /// close to each other.
    Gp,
}

/// What hv's glue does with an access to the configuration ports (`Outcome::Config`), under the
/// configuration lock, with CONFIG_ADDRESS as hv holds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PciOutcome {
    /// CONFIG_ADDRESS takes this value: a dword OUT to it.
    Latch(u32),
    /// IN returns this value: CONFIG_ADDRESS's own, or all ones from a hidden function.
    Value(u32),
    /// OUT is dropped: a write to a hidden function.
    Dropped,
    /// The glue writes CONFIG_ADDRESS to port CF8H, and then performs the access as the root
    /// issued it.
    Forward,
}

/// The number of I/O ports: an access that reaches past the last one wraps around to port 0.
pub const PORTS: u32 = 0x1_0000;

/// Whether the root's access to `port` exits: hv's port filter for the root.
pub fn exits(port: u16, config: &Config) -> (r: bool)
    ensures
        r == spec::exits(port, *config),
{
    let port = port as u32;
    in_uart(config.console, port, 1) || in_pm1(config.pm1a, port, 1) || in_pm1(config.pm1b, port, 1)
        || in_smi(config.smi, port, 1) || in_config(config.hidden, port, 1)
}

/// What hv does with the root's access of `size` bytes at `port`, an IN if `write` is `None` and
/// an OUT of `write` otherwise: for an access that wraps past FFFFh, which exits, `Gp`; for one
/// that touches a port hv owns or polices, which exits too, what the policy says; for any other,
/// `Forward`.
pub fn handle(port: u16, size: u32, write: Option<u32>, string: bool, config: &Config) -> (o:
    Outcome)
    requires
        size == 1 || size == 2 || size == 4,
    ensures
        o == spec::handle(port, size, write, string, *config),
{
    if port as u32 + size > PORTS {
        return Outcome::Gp;
    }
    if in_uart(config.console, port as u32, size) {
        if string {
            return Outcome::Gp;
        }
        return match write {
            None => Outcome::Value(ones(size)),
            Some(_) => Outcome::Dropped,
        };
    }
    let pci = in_config(config.hidden, port as u32, size);
    if string {
        return if in_pm1(config.pm1a, port as u32, size) || in_pm1(config.pm1b, port as u32, size)
            || in_smi(config.smi, port as u32, size) || pci {
            Outcome::Gp
        } else {
            Outcome::Forward
        };
    }
    if let Some(value) = write {
        let (typa, typb) = match config.s5 {
            Some(s5) => (Some(s5.0), Some(s5.1)),
            None => (None, None),
        };
        if refused(config.pm1a, typa, port as u32, size, value) || refused(
            config.pm1b,
            typb,
            port as u32,
            size,
            value,
        ) || s4bios(config.smi, port as u32, size, value) {
            return Outcome::Dropped;
        }
    }
    let smi = in_smi(config.smi, port as u32, size);
    if pci && smi {
        Outcome::Gp
    } else if pci {
        Outcome::Config
    } else if smi {
        Outcome::Smi
    } else {
        Outcome::Forward
    }
}

/// What hv's glue does with the root's access of `size` bytes at `port`, an IN if `write` is
/// `None` and an OUT of `write` otherwise, that `handle` answered with `Outcome::Config`, while
/// CONFIG_ADDRESS holds `address`. A dword at CONFIG_ADDRESS latches or reads hv's copy. An access
/// to CONFIG_DATA while `address` enables configuration and names a function in `hidden` reads all
/// ones, or is dropped. The glue forwards any other access, with CONFIG_ADDRESS written first, so the
/// processor never reaches a hidden function's configuration space on the root's behalf.
pub fn config(address: u32, port: u16, size: u32, write: Option<u32>, hidden: &[u16]) -> (o:
    PciOutcome)
    requires
        size == 1 || size == 2 || size == 4,
    ensures
        o == spec::config(address, port, size, write, hidden@),
{
    if port == CONFIG_ADDRESS && size == 4 {
        return match write {
            Some(value) => PciOutcome::Latch(value),
            None => PciOutcome::Value(address),
        };
    }
    if overlaps(port as u32, size, CONFIG_DATA, 4) && address & CONFIG_ENABLE != 0 && contains(
        hidden,
        ((address >> 8) & 0xffff) as u16,
    ) {
        return match write {
            Some(_) => PciOutcome::Dropped,
            None => PciOutcome::Value(ones(size)),
        };
    }
    PciOutcome::Forward
}

/// Whether `hidden` holds the function `function`.
fn contains(hidden: &[u16], function: u16) -> (r: bool)
    ensures
        r == hidden@.contains(function),
{
    let mut i = 0;
    while i < hidden.len()
        invariant
            i <= hidden.len(),
            forall|j: int| 0 <= j < i ==> hidden@[j] != function,
        decreases hidden.len() - i,
    {
        if hidden[i] == function {
            assert(hidden@[i as int] == function);
            return true;
        }
        i += 1;
    }
    false
}

/// Whether the access of `size` bytes at `port` touches a configuration port that hv polices:
/// CONFIG_ADDRESS's first port, or CONFIG_DATA's, where `hidden` names any function.
fn in_config(hidden: &[u16], port: u32, size: u32) -> (r: bool)
    requires
        1 <= size <= 4,
    ensures
        r == spec::in_config(hidden@, port as int, size as int),
{
    !hidden.is_empty() && (overlaps(port, size, CONFIG_ADDRESS, 1) || overlaps(
        port,
        size,
        CONFIG_DATA,
        4,
    ))
}

/// All ones in an access of `size` bytes.
fn ones(size: u32) -> (r: u32)
    ensures
        r == spec::ones(size),
{
    if size == 1 {
        0xff
    } else if size == 2 {
        0xffff
    } else {
        0xffff_ffff
    }
}

/// Whether the access of `size` bytes at `port` touches `len` ports from `first`.
fn overlaps(port: u32, size: u32, first: u16, len: u16) -> (r: bool)
    requires
        1 <= size <= 4,
    ensures
        r == spec::overlaps(port as int, size as int, first as int, len as int),
{
    port < first as u32 + len as u32 && (first as u32) < port + size
}

/// Whether the access of `size` bytes at `port` touches the UART at base port `console`.
fn in_uart(console: Option<u16>, port: u32, size: u32) -> (r: bool)
    requires
        1 <= size <= 4,
    ensures
        r == spec::in_uart(console, port as int, size as int),
{
    match console {
        Some(base) => overlaps(port, size, base, UART_LEN),
        None => false,
    }
}

/// Whether the access of `size` bytes at `port` touches PM1 control register `pm1`.
fn in_pm1(pm1: Option<Pm1>, port: u32, size: u32) -> (r: bool)
    requires
        1 <= size <= 4,
    ensures
        r == spec::in_pm1(pm1, port as int, size as int),
{
    match pm1 {
        Some(b) => overlaps(port, size, b.port, b.len),
        None => false,
    }
}

/// Whether hv drops the root's write of `value`, `size` bytes at `port`, to PM1 control register
/// `pm1`: it sets SLP_EN, in either of the register's first two bytes, with a sleep type other than
/// `allowed`.
fn refused(pm1: Option<Pm1>, allowed: Option<u8>, port: u32, size: u32, value: u32) -> (r: bool)
    requires
        1 <= size <= 4,
    ensures
        r == spec::refused(pm1, allowed, port as int, size as int, value),
{
    let b = match pm1 {
        Some(b) => b,
        None => return false,
    };
    let first = b.port as u32;
    b.len >= 2 && (asks(first, allowed, port, size, value) || asks(
        first + 1,
        allowed,
        port,
        size,
        value,
    ))
}

/// Whether the write of `value`, `size` bytes at `port`, writes the byte at port `control` with
/// SLP_EN set and a sleep type other than `allowed`.
fn asks(control: u32, allowed: Option<u8>, port: u32, size: u32, value: u32) -> (r: bool)
    requires
        1 <= size <= 4,
    ensures
        r == spec::asks(control as int, allowed, port as int, size as int, value),
{
    if control < port || control - port >= size {
        return false;
    }
    let byte = (value >> ((control - port) * 8)) & 0xff;
    if byte & SLP_EN == 0 {
        return false;
    }
    match allowed {
        Some(t) => (byte >> SLP_TYP_SHIFT) & 0x7 != t as u32,
        None => true,
    }
}

/// Whether the access of `size` bytes at `port` touches the SMI command port `smi`.
fn in_smi(smi: Option<Smi>, port: u32, size: u32) -> (r: bool)
    requires
        1 <= size <= 4,
    ensures
        r == spec::in_smi(smi, port as int, size as int),
{
    match smi {
        Some(s) => overlaps(port, size, s.port, 1),
        None => false,
    }
}

/// Whether hv drops the root's write of `value`, `size` bytes at `port`: it writes the S4BIOS
/// request to the SMI command port `smi`.
fn s4bios(smi: Option<Smi>, port: u32, size: u32, value: u32) -> (r: bool)
    requires
        1 <= size <= 4,
    ensures
        r == spec::s4bios(smi, port as int, size as int, value),
{
    let s = match smi {
        Some(s) => s,
        None => return false,
    };
    let at = s.port as u32;
    if at < port || at - port >= size {
        return false;
    }
    (value >> ((at - port) * 8)) & 0xff == s.s4bios as u32
}

} // verus!
