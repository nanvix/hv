// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `hvctl-msix` target: hv-ctl's MSI-X table and pending bit array in BAR0
//! (`hv_partition::hvctl::msix`), on the root's accesses, which the fuzzer picks at every width and
//! offset, misaligned ones and ones that span two pages included. hv refuses any access that isn't
//! 4 or 8 bytes, naturally aligned, with #GP (hv-ctl.md), and the model takes only the others, so
//! the target drops the refused ones and runs the rest. It keeps a shadow of BAR0, as hv-ctl.md
//! gives it at reset and as each write changes it, and checks that:
//! - at reset, every entry is masked, with its address and data 0, and every other offset reads 0;
//! - a read returns its doublewords, and changes nothing;
//! - after each write, the table and the PBA read as the shadow: a write changes only the table's
//!   doublewords that it covers, but Vector Control's reserved bits, and the PBA, which is
//!   read-only, and every other offset ignore it.
//!
//! At the end, all of BAR0 reads as the shadow.

use core::ops::Range;

use arbitrary::Arbitrary;
use hv_partition::hvctl::msix::Msix;

#[cfg(test)]
mod tests;

/// The accesses that a run makes at most, so that each input stays quick.
const ACCESSES: usize = 128;

/// BAR0's size, 8 KBytes, and its doublewords, as hv-ctl.md gives them.
const BAR0_SIZE: u16 = 0x2000;
const BAR0_DWORDS: usize = 0x800;

/// The PBA's doublewords, from offset 1000h: a bit for each of at most 255 entries.
const PBA: Range<usize> = 0x400..0x408;

/// The root's accesses to BAR0, with N entries in the table.
#[derive(Arbitrary, Debug)]
pub struct Input {
    /// The table's size, N, from 1 to 255 (0 stands for 1).
    pub entries: u8,
    pub accesses: Vec<Access>,
}

/// An access of the root: a read, or a write of `value`, of 1, 2, 4, or 8 bytes (`size` modulo 4
/// picks one) at `offset` in BAR0.
#[derive(Arbitrary, Debug)]
pub struct Access {
    pub write: bool,
    pub offset: u16,
    pub size: u8,
    pub value: u64,
}

/// The bits of BAR0's doubleword `i` that a write keeps, with `entries` entries: all of an entry's
/// Message Address and Message Data, only the mask (bit 0) of its Vector Control, and none past
/// the table.
fn kept(i: usize, entries: usize) -> u32 {
    if i >= 4 * entries {
        0
    } else if i % 4 == 3 {
        1
    } else {
        u32::MAX
    }
}

/// Checks that BAR0's doublewords in `range` read as `shadow`.
fn check(m: &Msix, shadow: &[u32], range: Range<usize>) {
    for i in range {
        let offset = u16::try_from(4 * i).unwrap();
        assert_eq!(m.read(offset, 4), u64::from(shadow[i]), "doubleword {i:#x}");
    }
}

/// Runs `input`'s accesses on a table at reset, checking each against the shadow.
pub fn run(input: Input) {
    let n = u16::from(input.entries.max(1));
    let entries = usize::from(n);
    let mut m = Msix::new(n);
    // At reset, each entry's Vector Control masks it, and every other doubleword is 0.
    let mut shadow: Vec<u32> = (0..BAR0_DWORDS)
        .map(|i| u32::from(i < 4 * entries && i % 4 == 3))
        .collect();
    check(&m, &shadow, 0..BAR0_DWORDS);
    for access in input.accesses.iter().take(ACCESSES) {
        let size = [1, 2, 4, 8][usize::from(access.size % 4)];
        let offset = access.offset % BAR0_SIZE;
        if size < 4 || !offset.is_multiple_of(u16::from(size)) {
            // hv refuses it with #GP, before the model.
            continue;
        }
        let (i, span) = (usize::from(offset / 4), usize::from(size / 4));
        if access.write {
            m.write(offset, size, access.value);
            for k in 0..span {
                let (keep, part) = (kept(i + k, entries), (access.value >> (32 * k)) as u32);
                shadow[i + k] = (shadow[i + k] & !keep) | (part & keep);
            }
            check(&m, &shadow, 0..4 * entries);
            check(&m, &shadow, PBA);
            check(&m, &shadow, i..i + span);
        } else {
            let expected = (0..span).fold(0, |v, k| v | (u64::from(shadow[i + k]) << (32 * k)));
            assert_eq!(m.read(offset, size), expected, "{access:?}");
        }
    }
    check(&m, &shadow, 0..BAR0_DWORDS);
}
