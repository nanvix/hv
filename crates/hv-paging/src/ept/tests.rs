// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

extern crate std;

fn attrs(write: bool, execute: bool, memtype: u8, ipat: bool) -> Attrs {
    let read = true;
    Attrs {
        read,
        write,
        execute,
        memtype,
        ipat,
        mark: false,
    }
}

#[test]
fn entries_have_the_architectural_bits() {
    assert_eq!(Ept::encode(Entry::Absent, 1), 0);
    assert_eq!(Ept::encode(Entry::Table { addr: 0x5000 }, 4), 0x5007);
    let ram = Entry::Page {
        addr: 0x1234_5000,
        attrs: attrs(true, true, 6, false),
    };
    assert_eq!(Ept::encode(ram, 1), 0x1234_5037);
    let rom = Entry::Page {
        addr: 0x4000_0000,
        attrs: attrs(false, true, 5, false),
    };
    assert_eq!(Ept::encode(rom, 2), 0x4000_00ad);
    let mmio = Entry::Page {
        addr: 0x4000_0000,
        attrs: attrs(true, false, 0, true),
    };
    assert_eq!(Ept::encode(mmio, 3), 0x4000_00c3);
}

#[test]
fn the_mark_is_bit_11_of_a_pages_entry() {
    let marked = Entry::Page {
        addr: 0x1234_5000,
        attrs: Attrs {
            mark: true,
            ..attrs(true, true, 6, false)
        },
    };
    assert_eq!(Ept::encode(marked, 1), 0x1234_5837);
    assert_eq!(Ept::decode(0x1234_5837, 1), marked);
    assert_eq!(
        Ept::decode(0x4000_08b7, 2),
        Entry::Page {
            addr: 0x4000_0000,
            attrs: Attrs {
                mark: true,
                ..attrs(true, true, 6, false)
            },
        }
    );
}

#[test]
fn decoding_an_encoding_gives_the_entry_back() {
    let mut entries = std::vec![Entry::Absent];
    for level in 1..=3 {
        for memtype in [0, 1, 4, 5, 6] {
            for flags in 0..16 {
                let a = Attrs {
                    mark: flags & 8 != 0,
                    ..attrs(flags & 1 != 0, flags & 2 != 0, memtype, flags & 4 != 0)
                };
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
                assert_eq!(Ept::decode(Ept::encode(*e, level), level), *e);
            }
        }
        if level >= 2 {
            let table = Entry::Table {
                addr: 0x000f_ffff_ffff_f000,
            };
            assert_eq!(Ept::decode(Ept::encode(table, level), level), table);
        }
    }
}

#[test]
fn decode_reads_bit_7_only_where_pages_may_be() {
    assert_eq!(
        Ept::decode(0x2000_0087, 4),
        Entry::Table { addr: 0x2000_0000 }
    );
    let page = Entry::Page {
        addr: 0x2000_0000,
        attrs: attrs(true, true, 0, false),
    };
    assert_eq!(Ept::decode(0x2000_0087, 2), page);
    assert_eq!(Ept::decode(0x2000_0080, 2), Entry::Absent);
    let execute_only = Entry::Page {
        addr: 0x2000_0000,
        attrs: Attrs {
            read: false,
            ..attrs(false, true, 0, false)
        },
    };
    assert_eq!(Ept::decode(0x2000_0084, 1), execute_only);
}

#[test]
fn memtype_of_reads_the_entrys_type() {
    for (code, memtype) in [
        (0, Some(MemType::Uncacheable)),
        (1, Some(MemType::WriteCombining)),
        (2, None),
        (3, None),
        (4, Some(MemType::WriteThrough)),
        (5, Some(MemType::WriteProtected)),
        (6, Some(MemType::WriteBack)),
        (7, None),
    ] {
        assert_eq!(
            Ept::memtype_of(attrs(true, true, code, false)),
            memtype,
            "code {code}"
        );
    }
}
