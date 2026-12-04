// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

const RW: Rights = Rights {
    read: true,
    write: true,
};

#[test]
fn encodes_tables_and_pages() {
    let table = Entry::Table { addr: 0x1234_5000 };
    assert_eq!(SecondStage::encode(table, 4), 0x1234_5003);
    let page = |addr, read, write| Entry::Page {
        addr,
        attrs: Rights { read, write },
    };
    assert_eq!(SecondStage::encode(page(0x7000, true, false), 1), 0x7001);
    assert_eq!(
        SecondStage::encode(page(0x20_0000, false, true), 2),
        0x20_0082
    );
    assert_eq!(
        SecondStage::encode(page(0xc000_0000, true, true), 3),
        0xc000_0083
    );
    assert_eq!(SecondStage::encode(Entry::Absent, 2), 0);
}

#[test]
fn decodes_what_it_encodes() {
    let entries = [
        (Entry::Table { addr: 0xfed9_0000 }, 2),
        (
            Entry::Page {
                addr: 0x8000_0000,
                attrs: RW,
            },
            3,
        ),
        (
            Entry::Page {
                addr: 0x40_0000,
                attrs: RW,
            },
            2,
        ),
        (
            Entry::Page {
                addr: 0x5000,
                attrs: RW,
            },
            1,
        ),
        (Entry::Absent, 4),
    ];
    for (entry, level) in entries {
        assert_eq!(
            SecondStage::decode(SecondStage::encode(entry, level), level),
            entry
        );
    }
}

#[test]
fn reads_hardware_entries() {
    // Not present without R or W, whatever else is set.
    assert_eq!(SecondStage::decode(0x1234_5080, 2), Entry::Absent);
    // PS makes a page only at levels 2 and 3.
    assert_eq!(
        SecondStage::decode(0x8000_0083, 4),
        Entry::Table { addr: 0x8000_0000 }
    );
    assert_eq!(
        SecondStage::decode(0x5003, 2),
        Entry::Table { addr: 0x5000 }
    );
}
