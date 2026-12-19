// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

const RW: Rights = Rights {
    read: true,
    write: true,
};

#[test]
fn tables_name_the_level_below_with_both_rights() {
    for (level, next) in [(2, 1), (3, 2), (4, 3)] {
        let e = AmdIo::encode(Entry::Table { addr: 0x1234_5000 }, level);
        assert_eq!(e, 0x1234_5001 | (next << 9) | IR | IW);
        assert_eq!(AmdIo::decode(e, level), Entry::Table { addr: 0x1234_5000 });
    }
}

#[test]
fn pages_carry_their_rights_and_next_level_zero() {
    let read = Rights {
        read: true,
        write: false,
    };
    for (level, addr, attrs, e) in [
        (1, 0x1000, read, 0x2000_0000_0000_1001),
        (2, 0x20_0000, RW, 0x6000_0000_0020_0001),
        (3, 0x4000_0000, RW, 0x6000_0000_4000_0001),
    ] {
        assert_eq!(AmdIo::encode(Entry::Page { addr, attrs }, level), e);
        assert_eq!(AmdIo::decode(e, level), Entry::Page { addr, attrs });
    }
}

#[test]
fn absent_entries_are_zero_and_nothing_above_level_3_is_a_page() {
    assert_eq!(AmdIo::encode(Entry::Absent, 4), 0);
    assert_eq!(AmdIo::decode(0, 4), Entry::Absent);
    // IR, IW, and a Next Level without PR are still absent.
    assert_eq!(AmdIo::decode(IR | IW | (3 << 9), 4), Entry::Absent);
    // Next Level 0 at level 4 is no page: hv never writes it, and `wf` rejects it.
    assert_eq!(
        AmdIo::decode(0x1000 | IR | IW | 1, 4),
        Entry::Table { addr: 0x1000 }
    );
}
