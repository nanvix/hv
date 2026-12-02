// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

extern crate std;

fn attrs(writable: bool, user: bool, no_execute: bool, global: bool, pat: u8) -> Attrs {
    Attrs {
        writable,
        user,
        no_execute,
        global,
        pat,
    }
}

#[test]
fn entries_have_the_architectural_bits() {
    assert_eq!(X64::encode(Entry::Absent, 1), 0);
    assert_eq!(X64::encode(Entry::Table { addr: 0x5000 }, 4), 0x5027);
    let data = Entry::Page {
        addr: 0x1234_5000,
        attrs: attrs(true, false, true, false, 0),
    };
    assert_eq!(X64::encode(data, 1), 0x8000_0000_1234_5063);
    let text = Entry::Page {
        addr: 0x4000_0000,
        attrs: attrs(false, false, false, true, 3),
    };
    assert_eq!(X64::encode(text, 2), 0x4000_01f9);
    let high_pat = Entry::Page {
        addr: 0x4000_0000,
        attrs: attrs(false, true, false, false, 4),
    };
    assert_eq!(X64::encode(high_pat, 3), 0x4000_10e5);
    assert_eq!(X64::encode(high_pat, 1), 0x4000_00e5);
}

#[test]
fn decoding_an_encoding_gives_the_entry_back() {
    let mut entries = std::vec![Entry::Absent];
    for level in 1..=3 {
        for pat in 0..8 {
            for flags in 0..16 {
                let a = attrs(
                    flags & 1 != 0,
                    flags & 2 != 0,
                    flags & 4 != 0,
                    flags & 8 != 0,
                    pat,
                );
                entries.push(Entry::Page {
                    addr: 0x4000_0000 << level,
                    attrs: a,
                });
            }
        }
    }
    for level in 1..=5 {
        for e in &entries {
            let fits = match e {
                Entry::Page { .. } => level <= 3,
                _ => true,
            };
            if fits {
                assert_eq!(X64::decode(X64::encode(*e, level), level), *e);
            }
        }
        if level >= 2 {
            let table = Entry::Table {
                addr: 0x000f_ffff_ffff_f000,
            };
            assert_eq!(X64::decode(X64::encode(table, level), level), table);
        }
    }
}

#[test]
fn decode_reads_ps_only_where_pages_may_be() {
    assert_eq!(
        X64::decode(0x2000_0083, 4),
        Entry::Table { addr: 0x2000_0000 }
    );
    let page = Entry::Page {
        addr: 0x2000_0000,
        attrs: attrs(true, false, false, false, 0),
    };
    assert_eq!(X64::decode(0x2000_0083, 2), page);
    assert_eq!(X64::decode(0x2000_0082, 2), Entry::Absent);
}
