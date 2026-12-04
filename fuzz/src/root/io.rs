// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's port I/O: hv-partition's port policy (`hv_partition::root::io`). A run checks what
//! root-partition.md says of it ("Intercepts"), with the SDM's port numbers and bits rather than
//! the policy's constants:
//! - hv's filter makes the root's accesses to COM1, while hv's console owns it, to the PM1 control
//!   registers, and to the SMI command port exit, and no others;
//! - COM1 reads return all ones and its writes are dropped;
//! - a write that sets SLP_EN in a PM1 control register is dropped unless its sleep type is the
//!   platform's S5, and every such write is dropped without one;
//! - a write of the FADT's S4BIOS_REQ to the SMI command port is dropped, and every other SMI
//!   command passes;
//! - string I/O to a port that hv owns or polices raises #GP;
//! - an access that wraps past FFFFh raises #GP: it reaches ports from 0 again, and it exits
//!   whatever the filter says (SDM Vol. 3C, 26.1.3);
//! - every other access is the root's own, and whatever hv doesn't forward exits to it.

use arbitrary::Arbitrary;
use hv_partition::root::io::{self, Outcome};

/// COM1's ports.
const COM1: u16 = 0x3f8;
const COM1_LEN: u16 = 8;

/// A PM1 control register's SLP_EN (bit 13) and SLP_TYP (bits 12:10), in its second byte.
const SLP_EN: u32 = 1 << 5;
const SLP_TYP_SHIFT: u32 = 2;

/// What the root's port I/O depends on (`io::Config`): whether hv's console owns COM1, the PM1a
/// and PM1b control registers, the PM1a and PM1b sleep types of S5, if the DSDT has \_S5_, and the
/// SMI command port and its S4BIOS_REQ value, if the FADT names one.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(crate) struct Ports {
    pub(crate) com1: bool,
    pub(crate) pm1a: Option<Pm1>,
    pub(crate) pm1b: Option<Pm1>,
    pub(crate) s5: Option<(u8, u8)>,
    pub(crate) smi: Option<(u16, u8)>,
}

/// A PM1 control register: its first port and its length (the FADT's PM1x_CNT_BLK and
/// PM1_CNT_LEN). The model makes it at least the 2 bytes that ACPI requires and hv's proof of T3
/// assumes (`lemma_confines`), and moves it so that it ends by FFFFh.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(crate) struct Pm1 {
    pub(crate) port: u16,
    pub(crate) len: u8,
}

/// A port: within 4 ports of COM1 (3F4H to 403H), of the PM1a or PM1b control register's first
/// port, or of the SMI command port, or any.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(crate) enum Port {
    Com1(u8),
    Pm1a(u8),
    Pm1b(u8),
    Smi(u8),
    Any(u16),
}

/// An access's size.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(super) enum Size {
    Byte,
    Word,
    Dword,
}

impl Pm1 {
    fn register(self) -> io::Pm1 {
        let len = u16::from(self.len).max(2);
        let last = 0x1_0000 - u32::from(len);
        let port = u32::from(self.port).min(last);
        io::Pm1 {
            port: port as u16,
            len,
        }
    }
}

impl Ports {
    /// The policy's configuration, with the model's PM1 registers (`Pm1`).
    pub(crate) fn config(self) -> io::Config {
        io::Config {
            com1: self.com1,
            pm1a: self.pm1a.map(Pm1::register),
            pm1b: self.pm1b.map(Pm1::register),
            s5: self.s5,
            smi: self.smi.map(|(port, s4bios)| io::Smi { port, s4bios }),
        }
    }
}

impl Port {
    pub(crate) fn value(self, c: &io::Config) -> u16 {
        let near = |first: u16, n: u8| first.wrapping_sub(4).wrapping_add(u16::from(n % 16));
        let first = |register: Option<io::Pm1>| register.map_or(0, |r| r.port);
        match self {
            Port::Com1(n) => near(COM1, n),
            Port::Pm1a(n) => near(first(c.pm1a), n),
            Port::Pm1b(n) => near(first(c.pm1b), n),
            Port::Smi(n) => near(c.smi.map_or(0, |s| s.port), n),
            Port::Any(port) => port,
        }
    }
}

impl Size {
    fn bytes(self) -> u32 {
        match self {
            Size::Byte => 1,
            Size::Word => 2,
            Size::Dword => 4,
        }
    }
}

/// Whether hv owns port `port`, COM1's, or polices it, a PM1 control register's or the SMI command
/// port.
fn exits(port: u16, c: &io::Config) -> bool {
    let within = |first: u16, len: u16| {
        let first = u32::from(first);
        (first..first + u32::from(len)).contains(&u32::from(port))
    };
    let policed = |register: Option<io::Pm1>| register.is_some_and(|r| within(r.port, r.len));
    let smi = c.smi.is_some_and(|s| s.port == port);
    (c.com1 && within(COM1, COM1_LEN)) || policed(c.pm1a) || policed(c.pm1b) || smi
}

/// The ports that an access of `size` bytes at `port` touches, past FFFFh to 0 and up.
fn touched(port: u16, size: u32) -> Vec<u16> {
    (0..size).map(|i| (u32::from(port) + i) as u16).collect()
}

/// What hv does with the root's access of `size` bytes at `port`, an IN if `write` is `None` and
/// an OUT of `write` otherwise, as root-partition.md states it.
fn expected(port: u16, size: u32, write: Option<u32>, string: bool, c: &io::Config) -> Outcome {
    if u32::from(port) + size > 0x1_0000 {
        return Outcome::Gp;
    }
    let ports = touched(port, size);
    if c.com1 && ports.iter().any(|p| (COM1..COM1 + COM1_LEN).contains(p)) {
        let ones = u32::MAX >> (32 - 8 * size);
        return match (string, write) {
            (true, _) => Outcome::Gp,
            (false, None) => Outcome::Value(ones),
            (false, Some(_)) => Outcome::Dropped,
        };
    }
    if string {
        return if ports.iter().any(|&p| exits(p, c)) {
            Outcome::Gp
        } else {
            Outcome::Forward
        };
    }
    let Some(value) = write else {
        return Outcome::Forward;
    };
    // The byte of the write that lands on port `at`, if any.
    let byte = |at: u16| {
        let i = ports.iter().position(|&p| p == at)?;
        Some((value >> (8 * i)) & 0xff)
    };
    // The register's second byte holds SLP_EN and SLP_TYP.
    let sleeps = |register: Option<io::Pm1>, s5: Option<u8>| {
        let Some(control) = register.and_then(|r| byte(r.port + 1)) else {
            return false;
        };
        let kind = (control >> SLP_TYP_SHIFT) & 0x7;
        control & SLP_EN != 0 && s5.is_none_or(|s5| kind != u32::from(s5))
    };
    let s4bios = c
        .smi
        .is_some_and(|s| byte(s.port) == Some(u32::from(s.s4bios)));
    let (typa, typb) = (c.s5.map(|s5| s5.0), c.s5.map(|s5| s5.1));
    if sleeps(c.pm1a, typa) || sleeps(c.pm1b, typb) || s4bios {
        Outcome::Dropped
    } else {
        Outcome::Forward
    }
}

/// Checks the root's access of `size` at `port`, an IN if `write` is `None` and an OUT of `write`
/// otherwise, string I/O if `string`, on a platform whose ports are `ports`.
pub(super) fn check(port: Port, size: Size, write: Option<u32>, string: bool, ports: &Ports) {
    let c = ports.config();
    let (port, size) = (port.value(&c), size.bytes());
    let accessed = touched(port, size);
    for &p in &accessed {
        assert_eq!(io::exits(p, &c), exits(p, &c), "{p:#x}");
    }
    let outcome = io::handle(port, size, write, string, &c);
    let expected = expected(port, size, write, string, &c);
    assert_eq!(outcome, expected, "{port:#x} {size} {write:x?} {string}");
    let wraps = u32::from(port) + size > 0x1_0000;
    if outcome != Outcome::Forward {
        assert!(wraps || accessed.iter().any(|&p| exits(p, &c)));
    }
}
