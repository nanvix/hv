// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's port I/O: hv-partition's port policy (`hv_partition::root::io`). A run checks what
//! root-partition.md says of it ("Intercepts"), with the SDM's port numbers and bits rather than
//! the policy's constants:
//! - hv's filter makes the root's accesses to COM1, while hv's console owns it, and to the PM1
//!   control registers exit, and no others;
//! - COM1 reads return all ones and its writes are dropped;
//! - a write that sets SLP_EN in a PM1 control register is dropped unless its sleep type is the
//!   platform's S5, and every such write is dropped without one;
//! - an access that wraps past FFFFh raises #GP, and so does string I/O to a port that hv owns or
//!   polices;
//! - every other access is the root's own, and whatever hv doesn't forward exits to it.
//!
//! An access that wraps past FFFFh would touch ports 0 and up, as the SDM has it (Vol. 3C,
//! 26.1.3), where hv may police ports, so hv refuses it whatever it would touch there. The model's
//! platforms have no SMI command port, where hv drops the root's S4BIOS requests too.

use arbitrary::Arbitrary;
use hv_partition::root::io::{self, Outcome};

/// COM1's ports.
const COM1: u16 = 0x3f8;
const COM1_LEN: u16 = 8;

/// A PM1 control register's SLP_EN (bit 13) and SLP_TYP (bits 12:10), in its second byte.
const SLP_EN: u32 = 1 << 5;
const SLP_TYP_SHIFT: u32 = 2;

/// The first port where the model has a PM1 control register: past those that a wrapping access
/// touches.
const FIRST_PM1: u32 = 4;

/// What the root's port I/O depends on (`io::Config`): whether hv's console owns COM1, the PM1a
/// and PM1b control registers, and the PM1a and PM1b sleep types of S5, if the DSDT has \_S5_. The
/// platform has no SMI command port.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(super) struct Ports {
    pub(super) com1: bool,
    pub(super) pm1a: Option<Pm1>,
    pub(super) pm1b: Option<Pm1>,
    pub(super) s5: Option<(u8, u8)>,
}

/// A PM1 control register: its first port and its length (the FADT's PM1x_CNT_BLK and
/// PM1_CNT_LEN). The model makes it at least the 2 bytes that ACPI requires and hv's proof of T3
/// assumes (`lemma_confines`), and moves it to port `FIRST_PM1` and up, so that it ends by FFFFh.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(super) struct Pm1 {
    pub(super) port: u16,
    pub(super) len: u8,
}

/// A port: within 4 ports of COM1 (3F4H to 403H), or of the PM1a or PM1b control register's first
/// port, or any.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(super) enum Port {
    Com1(u8),
    Pm1a(u8),
    Pm1b(u8),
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
        let port = u32::from(self.port).clamp(FIRST_PM1, last);
        io::Pm1 {
            port: port as u16,
            len,
        }
    }
}

impl Ports {
    fn config(self) -> io::Config {
        io::Config {
            com1: self.com1,
            pm1a: self.pm1a.map(Pm1::register),
            pm1b: self.pm1b.map(Pm1::register),
            s5: self.s5,
            smi: None,
        }
    }
}

impl Port {
    fn value(self, c: &io::Config) -> u16 {
        let near = |first: u16, n: u8| first.wrapping_sub(4).wrapping_add(u16::from(n % 16));
        let first = |register: Option<io::Pm1>| register.map_or(0, |r| r.port);
        match self {
            Port::Com1(n) => near(COM1, n),
            Port::Pm1a(n) => near(first(c.pm1a), n),
            Port::Pm1b(n) => near(first(c.pm1b), n),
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

/// Whether hv owns port `port`, COM1's, or polices it, a PM1 control register's.
fn exits(port: u16, c: &io::Config) -> bool {
    let within = |first: u16, len: u16| {
        let first = u32::from(first);
        (first..first + u32::from(len)).contains(&u32::from(port))
    };
    let policed = |register: Option<io::Pm1>| register.is_some_and(|r| within(r.port, r.len));
    (c.com1 && within(COM1, COM1_LEN)) || policed(c.pm1a) || policed(c.pm1b)
}

/// The ports that an access of `size` bytes at `port` touches, past FFFFh to 0 and up.
fn touched(port: u16, size: u32) -> Vec<u16> {
    (0..size).map(|i| (u32::from(port) + i) as u16).collect()
}

/// What hv does with the root's access of `size` bytes at `port`, an IN if `write` is `None` and
/// an OUT of `write` otherwise, as root-partition.md states it.
fn expected(port: u16, size: u32, write: Option<u32>, string: bool, c: &io::Config) -> Outcome {
    let ports = touched(port, size);
    let wraps = u32::from(port) + size > 0x1_0000;
    if c.com1 && ports.iter().any(|p| (COM1..COM1 + COM1_LEN).contains(p)) {
        let ones = u32::MAX >> (32 - 8 * size);
        return match (string, write) {
            (true, _) => Outcome::Gp,
            (false, None) => Outcome::Value(ones),
            (false, Some(_)) => Outcome::Dropped,
        };
    }
    if wraps {
        return Outcome::Gp;
    }
    if string {
        let polices = ports.iter().any(|&p| exits(p, c));
        return if polices {
            Outcome::Gp
        } else {
            Outcome::Forward
        };
    }
    let Some(value) = write else {
        return Outcome::Forward;
    };
    // The register's second byte holds SLP_EN and SLP_TYP: the byte of the write that lands there.
    let sleeps = |register: Option<io::Pm1>, s5: Option<u8>| {
        let Some(r) = register else {
            return false;
        };
        let Some(byte) = ports.iter().position(|&p| p == r.port + 1) else {
            return false;
        };
        let control = (value >> (8 * byte)) & 0xff;
        let kind = (control >> SLP_TYP_SHIFT) & 0x7;
        control & SLP_EN != 0 && s5.is_none_or(|s5| kind != u32::from(s5))
    };
    let (typa, typb) = (c.s5.map(|s5| s5.0), c.s5.map(|s5| s5.1));
    if sleeps(c.pm1a, typa) || sleeps(c.pm1b, typb) {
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
