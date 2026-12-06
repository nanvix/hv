// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `hvctl-config` target: hv-ctl's configuration space (`hv_partition::hvctl::config`), on the
//! root's accesses, which the fuzzer picks at every width and offset. hv refuses any access that
//! isn't 1, 2, or 4 bytes, naturally aligned, with #GP (hv-ctl.md), and the model takes only the
//! others, within the function's 4-KByte space, so the target drops the refused ones and runs the
//! rest. It checks them against hv-ctl.md's table, restated here:
//! - every bit that a write doesn't keep reads as the table fixes it;
//! - the space past the header reads 0;
//! - a read returns its doubleword's lanes;
//! - a write changes only the bits that it covers and the table lets the root set;
//! - BAR0 answers its size to writes of all ones, and takes its address back.

use arbitrary::Arbitrary;
use hv_abi_verus::hvctl::{
    BAR0_SIZE, CLASS, DEVICE_ID, PBA_OFFSET, REVISION, TABLE_OFFSET, VENDOR_ID,
};
use hv_partition::hvctl::config::{Config, REGS, SPACE};

#[cfg(test)]
mod tests;

/// The accesses that a run makes at most, so that each input stays quick.
const ACCESSES: usize = 256;

/// The device at reset, and the root's accesses to it.
#[derive(Arbitrary, Debug)]
pub struct Input {
    /// The register window's address, which the target aligns to BAR0's size.
    pub window: u64,
    /// The MSI-X table's size, N, from 1 to 255 (0 stands for 1).
    pub entries: u8,
    pub accesses: Vec<Access>,
}

/// An access of the root: a read, or a write of `value`, of `size` bytes at `offset`.
#[derive(Arbitrary, Debug)]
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
        4 => !(BAR0_SIZE as u32 - 1),
        5 => u32::MAX,
        16 => 0xc000_0000,
        _ => 0,
    }
}

/// What the other bits of doubleword `i` read, with `entries` MSI-X entries: the IDs, again as
/// the subsystem's, Capabilities List, the revision and class, BAR0's type (64-bit memory), the
/// capabilities pointer, MSI-X's ID and Table Size, and where the table and the PBA lie.
fn fixed(i: u16, entries: u16) -> u32 {
    match i {
        0 | 11 => u32::from(VENDOR_ID) | (u32::from(DEVICE_ID) << 16),
        1 => 1 << 20,
        2 => u32::from(REVISION) | (CLASS << 8),
        4 => 0x4,
        13 => 0x40,
        16 => 0x11 | (u32::from(entries - 1) << 16),
        17 => TABLE_OFFSET,
        18 => PBA_OFFSET,
        _ => 0,
    }
}

/// The low `size` bytes of a doubleword.
fn mask(size: u8) -> u32 {
    u32::MAX >> (32 - 8 * u32::from(size))
}

/// Checks that every doubleword from `from` on reads as the table fixes it, and 0 past the header.
fn check(c: &Config, entries: u16, from: u16, to: u16) {
    for i in from..to {
        let d = c.read(4 * i, 4);
        if i < REGS {
            assert_eq!(d & !writable(i), fixed(i, entries), "doubleword {i}");
        } else {
            assert_eq!(d, 0, "doubleword {i}, past the header");
        }
    }
}

/// Runs `input`'s accesses on a fresh configuration space, checking each against the table.
pub fn run(input: Input) {
    let window = input.window & !(BAR0_SIZE - 1);
    let entries = u16::from(input.entries.max(1));
    let mut c = Config::new(window, entries);
    check(&c, entries, 0, SPACE / 4);
    assert_eq!(
        [c.read(0x10, 4) & writable(4), c.read(0x14, 4)],
        [window as u32, (window >> 32) as u32]
    );
    for access in input.accesses.iter().take(ACCESSES) {
        let size = [1, 2, 4][usize::from(access.size % 3)];
        let offset = access.offset % SPACE;
        if offset % u16::from(size) != 0 {
            // hv refuses it with #GP, before the model.
            continue;
        }
        let (i, shift) = (offset / 4, u32::from(offset % 4) * 8);
        let before = c.read(4 * i, 4);
        if access.write {
            c.write(offset, size, access.value);
            let m = (mask(size) << shift) & writable(i);
            let expected = (before & !m) | (((access.value & mask(size)) << shift) & m);
            assert_eq!(c.read(4 * i, 4), expected, "{access:?}");
        } else {
            assert_eq!(
                c.read(offset, size),
                (before >> shift) & mask(size),
                "{access:?}"
            );
            assert_eq!(c.read(4 * i, 4), before, "a read changed {access:?}");
        }
        check(&c, entries, 0, REGS);
        check(&c, entries, i, i + 1);
    }
    check(&c, entries, 0, SPACE / 4);
    // BAR0's sizing, as an OS does it: all ones, the size back, then the address back.
    let (low, high) = (c.read(0x10, 4), c.read(0x14, 4));
    c.write(0x10, 4, u32::MAX);
    c.write(0x14, 4, u32::MAX);
    let size =
        ((u64::from(c.read(0x14, 4)) << 32) | u64::from(c.read(0x10, 4) & !0xf)).wrapping_neg();
    assert_eq!(size, BAR0_SIZE);
    c.write(0x10, 4, low);
    c.write(0x14, 4, high);
    assert_eq!([c.read(0x10, 4), c.read(0x14, 4)], [low, high]);
    assert_eq!(c.entries(), entries);
}
