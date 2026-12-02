// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec;

use super::{Segment, entry, write_gdt};
use crate::bytes::read_u64;

#[test]
fn gdt_matches_the_entry_segments() {
    let mut b = vec![0xff; 32];
    write_gdt(&mut b, 0);
    let e = entry(0x100_0000, 0x10_0000, 0x10_1000, 0x10_c000);
    assert_eq!(read_u64(&b, 0), 0);
    assert_eq!(read_u64(&b, 8), 0);
    // A descriptor's base, byte limit, and access rights, as loading its selector caches them.
    let cached = |selector: u16| {
        let d = read_u64(&b, selector as usize);
        let limit = (d & 0xffff) | ((d >> 32) & 0xf_0000);
        let limit = if d & (1 << 55) != 0 {
            limit << 12 | 0xfff
        } else {
            limit
        };
        Segment {
            selector,
            base: ((d >> 16) & 0xff_ffff) | ((d >> 32) & 0xff00_0000),
            limit: limit as u32,
            rights: (((d >> 40) & 0xff) | ((d >> 40) & 0xf000)) as u16,
        }
    };
    assert_eq!(cached(e.code.selector), e.code);
    assert_eq!(cached(e.data.selector), e.data);
    assert_eq!(e.rip, 0x100_0200);
    assert_eq!(e.gdt_limit, 31);
}
