// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's port I/O: hv-partition's port policy (`hv_partition::root::io`). A run checks what
//! root-partition.md says of it ("Intercepts"), with the SDM's port numbers and bits rather than
//! the policy's constants:
//! - hv's filter makes the root's accesses to the UART of hv's serial console, on whichever COM
//!   port hv.toml's `serial` puts it, to the PM1 control registers, to the SMI command port, and,
//!   where hv hides PCI functions (AMD's IOMMUs'), to CONFIG_ADDRESS's first port and to
//!   CONFIG_DATA exit, and no others;
//! - the console's reads return all ones and its writes are dropped;
//! - a write that sets SLP_EN in the first or second byte of a PM1 control register is dropped
//!   unless its sleep type is the platform's S5, and every such write is dropped without one;
//! - a write of the FADT's S4BIOS_REQ to the SMI command port is dropped, and hv's glue makes every
//!   other access to that port, unless it touches a configuration port too, which raises #GP;
//! - string I/O to a port that hv owns or polices raises #GP;
//! - an access that wraps past FFFFh raises #GP: it reaches ports from 0 again, and it exits
//!   whatever the filter says (SDM Vol. 3C, 26.1.3);
//! - any other access to the configuration ports goes to hv's glue, with CONFIG_ADDRESS as hv
//!   holds it: a dword at CONFIG_ADDRESS sets or reads hv's copy, and an access to CONFIG_DATA
//!   while that copy enables configuration and names a hidden function reads all ones, or is
//!   dropped. The glue forwards every other one;
//! - every other access is the root's own, and whatever hv doesn't forward exits to it.

use arbitrary::Arbitrary;
use hv_partition::root::io::{self, Outcome, PciOutcome};

/// The base ports of the PC's serial ports, COM1 to COM4, and the ports of each one's UART.
const COM: [u16; 4] = [0x3f8, 0x2f8, 0x3e8, 0x2e8];
const UART_LEN: u16 = 8;

/// PCI's configuration mechanism #1: CONFIG_ADDRESS, a dword at CF8H, and CONFIG_DATA, the dword
/// at CFCH, and CONFIG_ADDRESS's bit 31, which enables configuration accesses through CONFIG_DATA.
const CONFIG_ADDRESS: u16 = 0xcf8;
const CONFIG_DATA: u16 = 0xcfc;
const ENABLE: u32 = 1 << 31;

/// The functions that the model's platforms hide, by DeviceID (bus 15:8, device 7:3, function
/// 2:0): AMD's IOMMU at 00:00.2 and QEMU's amd-iommu at 00:02.0, as hv-partition's I/O tests have
/// them (tests/root_io.rs), or four IOMMUs, one per root complex, at 00:00.2, 40:00.2, 80:00.2,
/// and C0:00.2.
const TWO: [u16; 2] = [0x0002, 0x0010];
const FOUR: [u16; 4] = [0x0002, 0x4002, 0x8002, 0xc002];

/// A PM1 control register's SLP_EN (bit 13) and SLP_TYP (bits 12:10), in its second byte, and a
/// sleep control register's, in its only one, whose port a FADT may give at either byte.
const SLP_EN: u32 = 1 << 5;
const SLP_TYP_SHIFT: u32 = 2;

/// What the root's port I/O depends on (`io::Config`): the COM port of hv's serial console, if it
/// has one, the PM1a and PM1b control registers, the PM1a and PM1b sleep types of S5, if the DSDT
/// has \_S5_, the SMI command port and its S4BIOS_REQ value, if the FADT names one, and the PCI
/// functions that hv hides.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(crate) struct Ports {
    pub(crate) console: Option<Com>,
    pub(crate) pm1a: Option<Pm1>,
    pub(crate) pm1b: Option<Pm1>,
    pub(crate) s5: Option<(u8, u8)>,
    pub(crate) smi: Option<(u16, u8)>,
    pub(crate) hidden: Hidden,
}

/// The PCI functions that hv hides (`io::Config.hidden`), as AMD-Vi's take finds the IOMMUs in the
/// IVRS: none, as on Intel's platforms, two (`TWO`), or four (`FOUR`).
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(crate) enum Hidden {
    None,
    Two,
    Four,
}

/// CONFIG_ADDRESS as hv holds it when an access comes: whether it enables configuration, the
/// function that it names, and its other bits, the register's and the reserved ones.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(crate) struct Latch {
    pub(crate) enable: bool,
    pub(crate) function: Function,
    pub(crate) rest: u32,
}

/// The function in a CONFIG_ADDRESS: one of those that hv hides, by its index, if it hides any,
/// or any.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(crate) enum Function {
    Hidden(u8),
    Any(u16),
}

/// A PM1 control register: its first port and its length (the FADT's PM1x_CNT_BLK and
/// PM1_CNT_LEN). The model makes it at least the 2 bytes that ACPI requires and hv's proof of T3
/// assumes (`lemma_confines`), and moves it so that it ends by FFFFh.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(crate) struct Pm1 {
    pub(crate) port: u16,
    pub(crate) len: u8,
}

/// A COM port that hv.toml's `serial` may give hv's console.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(crate) enum Com {
    Com1,
    Com2,
    Com3,
    Com4,
}

/// A port: within 4 ports of the console's UART's base (of COM1's without a console), of the PM1a
/// or PM1b control register's first port, of the SMI command port, or of CONFIG_ADDRESS, or any.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(crate) enum Port {
    Console(u8),
    Pm1a(u8),
    Pm1b(u8),
    Smi(u8),
    Config(u8),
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

impl Com {
    fn base(self) -> u16 {
        COM[self as usize]
    }
}

impl Ports {
    /// The policy's configuration, with the model's PM1 registers (`Pm1`).
    pub(crate) fn config(self) -> io::Config {
        io::Config {
            console: self.console.map(Com::base),
            pm1a: self.pm1a.map(Pm1::register),
            pm1b: self.pm1b.map(Pm1::register),
            s5: self.s5,
            smi: self.smi.map(|(port, s4bios)| io::Smi { port, s4bios }),
            hidden: match self.hidden {
                Hidden::None => &[],
                Hidden::Two => &TWO,
                Hidden::Four => &FOUR,
            },
        }
    }
}

impl Latch {
    /// CONFIG_ADDRESS's value, where hv hides the functions `hidden`.
    pub(crate) fn value(self, hidden: &[u16]) -> u32 {
        let function = match self.function {
            Function::Hidden(i) if !hidden.is_empty() => hidden[usize::from(i) % hidden.len()],
            Function::Hidden(i) => u16::from(i),
            Function::Any(function) => function,
        };
        let enable = if self.enable { ENABLE } else { 0 };
        enable | (u32::from(function) << 8) | (self.rest & 0x7f00_00ff)
    }
}

impl Port {
    pub(crate) fn value(self, c: &io::Config) -> u16 {
        let near = |first: u16, n: u8| first.wrapping_sub(4).wrapping_add(u16::from(n % 16));
        let first = |register: Option<io::Pm1>| register.map_or(0, |r| r.port);
        match self {
            Port::Console(n) => near(c.console.unwrap_or(COM[0]), n),
            Port::Pm1a(n) => near(first(c.pm1a), n),
            Port::Pm1b(n) => near(first(c.pm1b), n),
            Port::Smi(n) => near(c.smi.map_or(0, |s| s.port), n),
            Port::Config(n) => near(CONFIG_ADDRESS, n),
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

/// Whether port `port` is one of the `len` ports from `first`.
fn within(port: u16, first: u16, len: u16) -> bool {
    let first = u32::from(first);
    (first..first + u32::from(len)).contains(&u32::from(port))
}

/// Whether port `port` is one of the console's UART's, if hv has a serial console.
fn console(port: u16, c: &io::Config) -> bool {
    c.console.is_some_and(|base| within(port, base, UART_LEN))
}

/// Whether hv owns port `port`, its console's UART's, or polices it, a PM1 control register's, the
/// SMI command port, or a configuration port where hv hides functions.
fn exits(port: u16, c: &io::Config) -> bool {
    let policed = |register: Option<io::Pm1>| register.is_some_and(|r| within(port, r.port, r.len));
    let smi = c.smi.is_some_and(|s| s.port == port);
    console(port, c) || policed(c.pm1a) || policed(c.pm1b) || smi || configuration(port, c)
}

/// Whether port `port` is a configuration port that hv polices: where it hides functions,
/// CONFIG_ADDRESS's first port, which every dword access to it touches, and CONFIG_DATA's four.
/// CF9H to CFBH are left to the root: CF9H is the platform's reset control.
fn configuration(port: u16, c: &io::Config) -> bool {
    !c.hidden.is_empty() && (port == CONFIG_ADDRESS || within(port, CONFIG_DATA, 4))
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
    if ports.iter().any(|&p| console(p, c)) {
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
    // What's left of an access that touches a configuration port, or the SMI command port, goes to
    // hv's glue. One that touches both raises #GP.
    let command = c.smi.is_some_and(|s| ports.contains(&s.port));
    let rest = match (ports.iter().any(|&p| configuration(p, c)), command) {
        (true, true) => Outcome::Gp,
        (true, false) => Outcome::Config,
        (false, true) => Outcome::Smi,
        (false, false) => Outcome::Forward,
    };
    let Some(value) = write else {
        return rest;
    };
    // The byte of the write that lands on port `at`, if any.
    let byte = |at: u16| {
        let i = ports.iter().position(|&p| p == at)?;
        Some((value >> (8 * i)) & 0xff)
    };
    // The register's first and second byte count alike.
    let sleeps = |register: Option<io::Pm1>, s5: Option<u8>| {
        let bytes = register.map_or([None; 2], |r| [byte(r.port), byte(r.port + 1)]);
        bytes.into_iter().flatten().any(|control| {
            let kind = (control >> SLP_TYP_SHIFT) & 0x7;
            control & SLP_EN != 0 && s5.is_none_or(|s5| kind != u32::from(s5))
        })
    };
    let s4bios = c
        .smi
        .is_some_and(|s| byte(s.port) == Some(u32::from(s.s4bios)));
    let (typa, typb) = (c.s5.map(|s5| s5.0), c.s5.map(|s5| s5.1));
    if sleeps(c.pm1a, typa) || sleeps(c.pm1b, typb) || s4bios {
        Outcome::Dropped
    } else {
        rest
    }
}

/// What hv's glue does with the root's access of `size` bytes at `port`, an IN if `write` is
/// `None` and an OUT of `write` otherwise, that the policy gives it, while it holds CONFIG_ADDRESS
/// as `address`, as root-partition.md states it. A dword at CONFIG_ADDRESS sets or reads hv's
/// copy. An access that touches CONFIG_DATA while `address` enables configuration and names a
/// function that hv hides, by its bus (23:16), device (15:11), and function (10:8) numbers, reads
/// all ones, or is dropped. Every other access is forwarded.
fn glue(address: u32, port: u16, size: u32, write: Option<u32>, hidden: &[u16]) -> PciOutcome {
    if port == CONFIG_ADDRESS && size == 4 {
        return write.map_or(PciOutcome::Value(address), PciOutcome::Latch);
    }
    let (bus, device, function) = (
        (address >> 16) & 0xff,
        (address >> 11) & 0x1f,
        (address >> 8) & 7,
    );
    let id = (bus << 8) | (device << 3) | function;
    let data = touched(port, size)
        .iter()
        .any(|&p| within(p, CONFIG_DATA, 4));
    if data && address & ENABLE != 0 && hidden.iter().any(|&f| u32::from(f) == id) {
        return match write {
            None => PciOutcome::Value(u32::MAX >> (32 - 8 * size)),
            Some(_) => PciOutcome::Dropped,
        };
    }
    PciOutcome::Forward
}

/// Checks the root's access of `size` at `port`, an IN if `write` is `None` and an OUT of `write`
/// otherwise, string I/O if `string`, on a platform whose ports are `ports`, and, if it goes to
/// hv's glue, the glue's answer while it holds `latch`.
pub(super) fn check(
    port: Port,
    size: Size,
    write: Option<u32>,
    string: bool,
    ports: &Ports,
    latch: Latch,
) {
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
    if outcome == Outcome::Config {
        let address = latch.value(c.hidden);
        assert_eq!(
            io::config(address, port, size, write, c.hidden),
            glue(address, port, size, write, c.hidden),
            "{address:#x} {port:#x} {size} {write:x?}"
        );
    }
}
