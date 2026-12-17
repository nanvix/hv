// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `hvctl-config` target: hv-ctl's configuration space (`hv_partition::hvctl::config`), on the
//! root's accesses, which the fuzzer picks at every width and offset. hv refuses any access that
//! isn't 1, 2, or 4 bytes, naturally aligned, with #GP (hv-ctl.md), and the model takes only the
//! others, within the function's 4-KByte space, so the target drops the refused ones and runs the
//! rest. It keeps a shadow of the header, as hv-ctl.md's table gives it at reset and as each write
//! changes it, and after each access checks that:
//! - every doubleword of the header reads as the shadow, and the space past it reads 0;
//! - a read returns its doubleword's lanes, and changes nothing;
//! - a write changes only the bits that it covers and that the table lets the root set.
//!
//! At the end, BAR0 answers its size to writes of all ones, and takes its address back.

use arbitrary::Arbitrary;
use hv_partition::hvctl::config::{Config, REGS, SPACE};

mod seeds;
#[cfg(test)]
mod tests;

pub use seeds::seeds;

/// The accesses that a run makes at most, so that each input stays quick.
const ACCESSES: usize = 256;

/// BAR0's size, 8 KBytes, as hv-ctl.md gives it.
const BAR0_SIZE: u64 = 0x2000;

/// The device at reset, and the root's accesses to it.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
pub struct Input {
    /// The register window's address, which the target aligns to BAR0's size.
    pub window: u64,
    /// The MSI-X table's size, N, from 1 to 255 (0 stands for 1).
    pub entries: u8,
    pub accesses: Vec<Access>,
}

/// An access of the root: a read, or a write of `value`, of `size` bytes at `offset`.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
pub struct Access {
    pub write: bool,
    pub offset: u16,
    pub size: u8,
    pub value: u32,
}

/// The bits of the header's doubleword `i` that a write keeps (hv-ctl.md's table): Command's
/// enables, the cache line size, BAR0's address, the interrupt line, and Message Control's
/// Function Mask and MSI-X Enable.
fn writable(i: u16) -> u32 {
    match i {
        1 => 0x0406,
        3 | 15 => 0xff,
        4 => 0xffff_e000,
        5 => u32::MAX,
        16 => 0xc000_0000,
        _ => 0,
    }
}

/// What the other bits of doubleword `i` read, with `entries` MSI-X entries, as literals from
/// hv-ctl.md's table, so that a wrong constant in hv-abi shows: the IDs (provisional, per its
/// identity paragraph), again as the subsystem's, Capabilities List, the revision and class, BAR0's
/// type (64-bit memory), the capabilities pointer, MSI-X's ID and Table Size, and the PBA's offset
/// (the table's is 0).
fn fixed(i: u16, entries: u16) -> u32 {
    match i {
        0 | 11 => 0x6876_1414,
        1 => 1 << 20,
        2 => 0x0880_0001,
        4 => 0x4,
        13 => 0x40,
        16 => 0x11 | (u32::from(entries - 1) << 16),
        18 => 0x1000,
        _ => 0,
    }
}

/// The header at reset: the fixed bits, with BAR0 holding `window` and every other writable bit 0.
fn reset(window: u64, entries: u16) -> [u32; REGS as usize] {
    core::array::from_fn(|i| {
        let start = match i {
            4 => window as u32,
            5 => (window >> 32) as u32,
            _ => 0,
        };
        fixed(i as u16, entries) | start
    })
}

/// The low `size` bytes of a doubleword.
fn mask(size: u8) -> u32 {
    u32::MAX >> (32 - 8 * u32::from(size))
}

/// Checks that doublewords `from` to `to` read as `shadow`, and as 0 past the header.
fn check(c: &Config, shadow: &[u32], from: u16, to: u16) {
    for i in from..to {
        let expected = shadow.get(usize::from(i)).copied().unwrap_or(0);
        assert_eq!(c.read(4 * i, 4), expected, "doubleword {i}");
    }
}

/// Runs `input`'s accesses on a fresh configuration space, checking each against the shadow.
pub fn run(input: Input) {
    let window = input.window & !(BAR0_SIZE - 1);
    let entries = u16::from(input.entries.max(1));
    let mut c = Config::new(window, entries);
    let mut shadow = reset(window, entries);
    check(&c, &shadow, 0, SPACE / 4);
    for access in input.accesses.iter().take(ACCESSES) {
        let size = [1, 2, 4][usize::from(access.size % 3)];
        let offset = access.offset % SPACE;
        if !offset.is_multiple_of(u16::from(size)) {
            // hv refuses it with #GP, before the model.
            continue;
        }
        let (i, shift) = (offset / 4, u32::from(offset % 4) * 8);
        if access.write {
            c.write(offset, size, access.value);
            if let Some(d) = shadow.get_mut(usize::from(i)) {
                let m = (mask(size) << shift) & writable(i);
                *d = (*d & !m) | (((access.value & mask(size)) << shift) & m);
            }
        } else {
            let d = shadow.get(usize::from(i)).copied().unwrap_or(0);
            let lanes = (d >> shift) & mask(size);
            assert_eq!(c.read(offset, size), lanes, "{access:?}");
        }
        check(&c, &shadow, 0, REGS);
        check(&c, &shadow, i, i + 1);
    }
    check(&c, &shadow, 0, SPACE / 4);
    // BAR0's sizing, as an OS does it: all ones, the size back, then the address back.
    let (low, high) = (c.read(0x10, 4), c.read(0x14, 4));
    c.write(0x10, 4, u32::MAX);
    c.write(0x14, 4, u32::MAX);
    let size = (u64::from(c.read(0x14, 4)) << 32) | u64::from(c.read(0x10, 4) & !0xf);
    assert_eq!(size.wrapping_neg(), BAR0_SIZE);
    c.write(0x10, 4, low);
    c.write(0x14, 4, high);
    assert_eq!([c.read(0x10, 4), c.read(0x14, 4)], [low, high]);
    assert_eq!(c.entries(), entries);
}
