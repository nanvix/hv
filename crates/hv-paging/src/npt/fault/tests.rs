// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_hwspec::svm::npt::NptCaps;

use super::malformed_in;
use crate::format::{Entry, Format};
use crate::mem::Load;
use crate::npt::{Attrs, Npt};
use crate::table::index;

extern crate std;

/// The tables of one walk: the entry that it reads at each level, 4 to 1, in the tables at
/// `frame(4)` to `frame(1)`. Every other entry is absent.
struct Walk {
    gpa: u64,
    entries: [u64; 4],
}

fn frame(level: u64) -> u64 {
    (5 - level) << 12
}

impl Load for Walk {
    fn load(&self, table: u64, i: u64) -> u64 {
        let level = 5 - (table >> 12);
        assert!((1..=4).contains(&level), "a table that no entry names");
        if i == index(self.gpa, level) {
            self.entries[4 - level as usize]
        } else {
            0
        }
    }
}

/// hv's host on a processor with 48-bit addresses and 1-GByte pages.
fn caps() -> NptCaps {
    NptCaps {
        page_1g: true,
        phys_width: 48,
        nxe: true,
        la57: false,
    }
}

fn table(level: u64) -> u64 {
    Npt::encode(Entry::Table { addr: frame(level) }, level + 1)
}

/// hv's entry for a page at `level`, its address and rights chosen so that no bit is reserved.
fn page(level: u64) -> u64 {
    let attrs = Attrs {
        writable: true,
        no_execute: true,
        pat: 7,
        mark: true,
    };
    Npt::encode(
        Entry::Page {
            addr: 0xffff_c000_0000,
            attrs,
        },
        level,
    )
}

/// hv's tables that map `GPA` with a page at `level`, or with none (level 0).
fn mapped(level: usize) -> [u64; 4] {
    let mut entries = [table(3), table(2), table(1), 0];
    if level != 0 {
        entries[4 - level] = page(level as u64);
    }
    entries
}

const GPA: u64 = 0x12_3456_7000;

fn malformed(entries: [u64; 4], gpa: u64, caps: &NptCaps) -> bool {
    malformed_in(&Walk { gpa, entries }, frame(4), gpa, caps).0
}

#[test]
fn hvs_own_tables_never_explain_the_fault() {
    // Past a 4-level walk's reach; AMD's reserved range, the top 12 GBytes of 48 bits; and its end.
    let refused = [1 << 48, (1 << 51) | GPA, 0xfffd_0000_0000, 0xffff_ffff_f000];
    for gpa in refused.into_iter().chain([0, GPA]) {
        for level in 0..=3 {
            assert!(!malformed(mapped(level), gpa, &caps()), "{gpa:#x} {level}");
        }
        assert!(!malformed([0; 4], gpa, &caps()), "{gpa:#x}");
    }
}

#[test]
fn an_entry_with_a_reserved_bit_explains_it() {
    // The page's level in hv's tables (0 for none), the level of the entry, and the bit forged there.
    let forged = [
        (1, 4, 48),
        (1, 3, 51),
        (1, 2, 48),
        (1, 1, 51),
        (2, 2, 48),
        (3, 3, 51),
        // PS and bit 8 in a PML4E, and the low address bits of pages of 1 GByte and of 2 MBytes.
        (1, 4, 7),
        (1, 4, 8),
        (3, 3, 13),
        (3, 3, 29),
        (2, 2, 13),
        (2, 2, 20),
    ];
    for (page, level, bit) in forged {
        let mut entries = mapped(page);
        entries[4 - level] |= 1u64 << bit;
        for gpa in [GPA, (1 << 48) | GPA] {
            assert!(malformed(entries, gpa, &caps()), "{page} {level} {bit}");
        }
        // The walk doesn't come to an entry below one that's absent.
        if level < 4 {
            entries[4 - level - 1] = 0;
            assert!(!malformed(entries, GPA, &caps()), "{page} {level} {bit}");
        }
    }
}

#[test]
fn the_processor_decides_which_bits_are_reserved() {
    let with = |change: fn(&mut NptCaps)| {
        let mut caps = caps();
        change(&mut caps);
        caps
    };
    // Bits 51:48 with 52-bit addresses, NX without EFER.NXE, and 1-GByte pages without support.
    let mut high = mapped(1);
    high[3] |= 0xf << 48;
    assert!(!malformed(high, GPA, &with(|caps| caps.phys_width = 52)));
    assert!(malformed(high, GPA, &with(|caps| caps.phys_width = 51)));
    assert!(malformed(mapped(1), GPA, &with(|caps| caps.nxe = false)));
    assert!(malformed(
        mapped(3),
        GPA,
        &with(|caps| caps.page_1g = false)
    ));
    assert!(!malformed(
        mapped(2),
        GPA,
        &with(|caps| caps.page_1g = false)
    ));
    // Bits that software may use: 62:52, 11:9, and G in a page's entry.
    let mut soft = mapped(1);
    for entry in &mut soft {
        *entry |= (0x7ff << 52) | (7 << 9);
    }
    soft[3] |= 1 << 8;
    assert!(!malformed(soft, GPA, &caps()));
}
