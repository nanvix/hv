// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

extern crate std;

fn attrs(writable: bool, no_execute: bool, pat: u8, mark: bool) -> Attrs {
    Attrs {
        writable,
        no_execute,
        pat,
        mark,
    }
}

#[test]
fn entries_are_user_accessed_and_dirty() {
    assert_eq!(Npt::encode(Entry::Absent, 1), 0);
    assert_eq!(Npt::encode(Entry::Table { addr: 0x5000 }, 4), 0x5067);
    assert_eq!(Npt::decode(0x5027, 4), Entry::Table { addr: 0x5000 });
    let data = Entry::Page {
        addr: 0x1234_5000,
        attrs: attrs(true, true, 0, false),
    };
    assert_eq!(Npt::encode(data, 1), 0x8000_0000_1234_5067);
    let marked = Entry::Page {
        addr: 0x4000_0000,
        attrs: attrs(false, false, 3, true),
    };
    assert_eq!(Npt::encode(marked, 2), 0x4000_08fd);
    let high_pat = Entry::Page {
        addr: 0x4000_0000,
        attrs: attrs(false, false, 4, false),
    };
    assert_eq!(Npt::encode(high_pat, 3), 0x4000_10e5);
    assert_eq!(Npt::encode(high_pat, 1), 0x4000_00e5);
}

#[test]
fn decoding_an_encoding_gives_the_entry_back() {
    let mut entries = std::vec![Entry::Absent];
    for level in 1..=3 {
        for pat in 0..8 {
            for flags in 0..8 {
                let a = attrs(flags & 1 != 0, flags & 2 != 0, pat, flags & 4 != 0);
                entries.push(Entry::Page {
                    addr: 0x4000_0000 << level,
                    attrs: a,
                });
            }
        }
    }
    for level in 1..=4 {
        for e in &entries {
            let fits = match e {
                Entry::Page { .. } => level <= 3,
                _ => true,
            };
            if fits {
                assert_eq!(Npt::decode(Npt::encode(*e, level), level), *e);
            }
        }
        if level >= 2 {
            let table = Entry::Table {
                addr: 0x000f_ffff_ffff_f000,
            };
            assert_eq!(Npt::decode(Npt::encode(table, level), level), table);
        }
    }
}

#[test]
fn a_page_selects_the_entry_of_hvs_pat_that_holds_its_type() {
    let memtypes = [
        MemType::Uncacheable,
        MemType::WriteCombining,
        MemType::WriteThrough,
        MemType::WriteProtected,
        MemType::WriteBack,
    ];
    for memtype in memtypes {
        for flags in 0..8 {
            let rights = Rights {
                read: true,
                write: flags & 1 != 0,
                execute: flags & 2 != 0,
            };
            let mark = flags & 4 != 0;
            let page = Entry::Page {
                addr: 0x4000_0000,
                attrs: Npt::make_page(rights, memtype, true, mark),
            };
            for level in 1..=3 {
                let Entry::Page { attrs, .. } = Npt::decode(Npt::encode(page, level), level) else {
                    panic!("a page's entry decodes to a page");
                };
                assert_eq!(
                    (crate::hv::PAT >> (8 * attrs.pat)) & 0xff,
                    memtype.code() as u64
                );
                assert_eq!(Npt::rights_of(attrs), rights);
                assert_eq!(Npt::marked(attrs), mark);
            }
        }
    }
}

#[test]
fn decode_reads_ps_only_where_pages_may_be() {
    assert_eq!(
        Npt::decode(0x2000_00e7, 4),
        Entry::Table { addr: 0x2000_0000 }
    );
    let page = Entry::Page {
        addr: 0x2000_0000,
        attrs: attrs(true, false, 0, false),
    };
    assert_eq!(Npt::decode(0x2000_00e7, 2), page);
    assert_eq!(Npt::decode(0x2000_00e6, 2), Entry::Absent);
}

#[test]
fn memtype_of_reads_hvs_pat() {
    let expected = [
        Some(MemType::WriteBack),
        Some(MemType::WriteThrough),
        None,
        Some(MemType::Uncacheable),
        Some(MemType::WriteCombining),
        Some(MemType::WriteProtected),
        None,
        Some(MemType::Uncacheable),
    ];
    for (pat, memtype) in (0u8..).zip(expected) {
        assert_eq!(
            Npt::memtype_of(attrs(true, false, pat, false)),
            memtype,
            "pat {pat}"
        );
    }
    for memtype in [
        MemType::Uncacheable,
        MemType::WriteCombining,
        MemType::WriteThrough,
        MemType::WriteProtected,
        MemType::WriteBack,
    ] {
        let page = Npt::make_page(
            Rights {
                read: true,
                write: true,
                execute: true,
            },
            memtype,
            true,
            false,
        );
        assert_eq!(Npt::memtype_of(page), Some(memtype));
    }
}
