// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec;
use std::vec::Vec;

use super::{Segment, TABLES_SIZE, entry, write_gdt, write_tables};
use crate::bytes::read_u64;
use crate::linux::place::Span;

/// Where the tests' tables lie.
const PHYS: u64 = 0x10_1000;

/// The address bits of a page-table entry.
const ADDR: u64 = 0x000f_ffff_ffff_f000;

/// The tables for the kernel's window `start..end`.
fn tables(start: u64, end: u64) -> Vec<u8> {
    let mut b = vec![0xff; TABLES_SIZE + 16];
    b[8..8 + TABLES_SIZE].fill(0);
    write_tables(&mut b, 8, PHYS, Span { start, end });
    assert!(
        b[..8]
            .iter()
            .chain(&b[8 + TABLES_SIZE..])
            .all(|&x| x == 0xff)
    );
    b[8..8 + TABLES_SIZE].to_vec()
}

/// What the tables `b` translate `a` to, walking them as the processor's 4-level paging does.
fn walk(b: &[u8], a: u64) -> Option<u64> {
    let entry = |table: u64, shift: u32| {
        let e = read_u64(
            b,
            (table - PHYS) as usize + 8 * ((a >> shift) & 511) as usize,
        );
        (e & 1 != 0).then_some(e)
    };
    let pml4e = entry(PHYS, 39)?;
    let pdpte = entry(pml4e & ADDR, 30)?;
    let pde = entry(pdpte & ADDR, 21)?;
    assert!(pml4e & 0x80 == 0 && pdpte & 0x80 == 0 && pde & 0x80 != 0);
    Some(pde & ADDR & !0x1f_ffff | a & 0x1f_ffff)
}

/// The tables map each of `addresses` to itself.
fn identity(b: &[u8], addresses: &[u64]) {
    for &a in addresses {
        assert_eq!(walk(b, a), Some(a), "{a:#x}");
    }
}

#[test]
fn map_the_first_4_gib_to_themselves() {
    let b = tables(0x100_0000, 0x500_0000);
    identity(
        &b,
        &[
            0,
            0x9_f000,
            0x100_0200,
            0x7fff_ffff,
            0xfee0_0000,
            0xffff_ffff,
        ],
    );
    assert_eq!(walk(&b, 0x1_0000_0000), None);
}

#[test]
fn map_the_regions_of_a_window_above_4_gib() {
    let (start, end) = (0x1_7000_0000, 0x1_f000_0000);
    let b = tables(start, end);
    identity(&b, &[0xffff_ffff, start, 0x1_8000_0000, end - 1]);
    assert_eq!(walk(&b, 0x1_0000_0000), None);
    assert_eq!(walk(&b, 0x2_0000_0000), None);
    let crossing = tables(0xf000_0000, 0x1_1000_0000);
    identity(&crossing, &[0xf000_0000, 0x1_0000_0000, 0x1_0fff_ffff]);
}

#[test]
fn fit_the_longest_window_far_up() {
    let start = 0x7e_7fe0_0000;
    let end = start + u32::MAX as u64;
    let b = tables(start, end);
    identity(&b, &[0, start, 0x7f_0000_0000, end - 1]);
    assert!(b[TABLES_SIZE - 8..].iter().any(|&x| x != 0));
}

#[test]
fn gdt_matches_the_entry_segments() {
    let mut b = vec![0xff; 32];
    write_gdt(&mut b, 0);
    let e = entry(0x100_0000, 0x10_0000, PHYS, 0x10_c000);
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
