// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The seed corpus, fuzz/corpus/hvctl-config/: the root's configuration reads and writes, as Linux
//! makes them when it enumerates hv-ctl and enables its MSI-X vectors, and as a sweep of the header
//! at every width, through each writable register, and past the header (hv-ctl.md, "Its
//! configuration space").
//!
//! [`Input::to_bytes`] gives the bytes that libFuzzer passes for an input ([`Encoder`]). `cargo run
//! --manifest-path fuzz/Cargo.toml --no-default-features --example seeds` writes the corpus, and
//! the tests check that it decodes into these inputs and is up to date.

use super::{Access, Input};
use crate::encode::Encoder;

/// The register window of the tests, aligned to BAR0's size, and N, one entry per root CPU.
const WINDOW: u64 = 0x7ffe_c000;
const ENTRIES: u8 = 4;

/// The header's doublewords, 00h to 48h.
const HEADER: u16 = 19;

/// A write of `value`, `size` bytes at `offset`, or a read if `value` is `None`.
pub(super) fn access(offset: u16, size: u8, value: Option<u32>) -> Access {
    Access {
        write: value.is_some(),
        offset,
        // `run` takes the size modulo 3, as an index into 1, 2, and 4.
        size: match size {
            1 => 0,
            2 => 1,
            _ => 2,
        },
        value: value.unwrap_or(0),
    }
}

fn read(offset: u16, size: u8) -> Access {
    access(offset, size, None)
}

fn write(offset: u16, size: u8, value: u32) -> Access {
    access(offset, size, Some(value))
}

/// Linux's sizing of the BAR at `offset`: it saves the BAR, writes `ones`, reads the size back, and
/// restores what it saved.
fn sizing(offset: u16, ones: u32, saved: u32) -> [Access; 4] {
    [
        read(offset, 4),
        write(offset, 4, ones),
        read(offset, 4),
        write(offset, 4, saved),
    ]
}

/// Linux's scan of the function: the IDs, the header type, the class, the interrupt pin and line,
/// the sizing of the six BARs and the expansion ROM, the subsystem IDs, the walk of the capability
/// list to MSI-X, and the MSI-X Enable that it clears before the driver binds.
fn enumeration() -> Vec<Access> {
    let mut accesses = vec![
        read(0x00, 4),
        read(0x0e, 1),
        read(0x08, 4),
        read(0x3d, 1),
        read(0x3c, 1),
        read(0x04, 2),
    ];
    accesses.extend(sizing(0x10, u32::MAX, WINDOW as u32 | 0x4));
    accesses.extend(sizing(0x14, u32::MAX, (WINDOW >> 32) as u32));
    for bar in [0x18, 0x1c, 0x20, 0x24] {
        accesses.extend(sizing(bar, u32::MAX, 0));
    }
    accesses.extend(sizing(0x30, 0xffff_f800, 0));
    accesses.extend([
        read(0x2c, 2),
        read(0x2e, 2),
        read(0x06, 2),
        read(0x34, 1),
        read(0x40, 2),
        read(0x42, 2),
        write(0x42, 2, u32::from(ENTRIES) - 1),
    ]);
    accesses
}

/// Linux's enabling of the function and of its MSI-X vectors: memory decode, bus mastering, and
/// the cache line size; MSI-X enabled with every vector masked, while it reads the table's and the
/// PBA's offsets; INTx disabled; and the vectors unmasked.
fn msix_enable() -> Vec<Access> {
    let control = u32::from(ENTRIES) - 1;
    vec![
        read(0x04, 2),
        write(0x04, 2, 0x0002),
        write(0x04, 2, 0x0006),
        write(0x0c, 1, 0x10),
        read(0x42, 2),
        write(0x42, 2, 0xc000 | control),
        read(0x44, 4),
        read(0x48, 4),
        read(0x04, 2),
        write(0x04, 2, 0x0406),
        write(0x42, 2, 0x8000 | control),
        read(0x42, 2),
    ]
}

/// A read of every byte, word, and doubleword of the header.
fn every_width() -> Vec<Access> {
    [1, 2, 4]
        .into_iter()
        .flat_map(|size| {
            (0..4 * HEADER)
                .step_by(usize::from(size))
                .map(move |offset| read(offset, size))
        })
        .collect()
}

/// All ones and then 0 written to each doubleword of the header, each read back.
fn writes() -> Vec<Access> {
    (0..HEADER)
        .flat_map(|i| {
            let offset = 4 * i;
            [
                write(offset, 4, u32::MAX),
                read(offset, 4),
                write(offset, 4, 0),
                read(offset, 4),
            ]
        })
        .collect()
}

/// Reads and writes past the header, up to the space's last byte, which read 0 and change nothing.
fn past_header() -> Vec<Access> {
    vec![
        read(0x4c, 4),
        write(0x4c, 4, u32::MAX),
        read(0x4c, 4),
        write(0x100, 4, u32::MAX),
        read(0x100, 4),
        read(0xffc, 4),
        write(0xffe, 2, u32::MAX),
        read(0xfff, 1),
    ]
}

/// The seeds, by name.
pub fn seeds() -> Vec<(&'static str, Input)> {
    let input = |accesses| Input {
        window: WINDOW,
        entries: ENTRIES,
        accesses,
    };
    // The highest window and the largest table: Message Control holds N - 1, FEh.
    let largest = Input {
        window: u64::MAX,
        entries: u8::MAX,
        accesses: vec![
            read(0x10, 4),
            read(0x14, 4),
            read(0x42, 2),
            write(0x42, 2, 0xc0fe),
            read(0x40, 4),
        ],
    };
    vec![
        ("enumeration", input(enumeration())),
        ("msix-enable", input(msix_enable())),
        ("every-width", input(every_width())),
        ("writes", input(writes())),
        ("past-header", input(past_header())),
        ("largest", largest),
    ]
}

impl Input {
    /// The bytes that libFuzzer passes for this input.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Encoder::default();
        out.u64(self.window);
        out.u8(self.entries);
        out.items(&self.accesses, Access::encode);
        out.0
    }
}

impl Access {
    fn encode(&self, out: &mut Encoder) {
        out.bool(self.write);
        out.u16(self.offset);
        out.u8(self.size);
        out.u32(self.value);
    }
}
