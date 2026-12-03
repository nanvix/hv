// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::alloc::{Layout, alloc, dealloc};
use std::vec;
use std::vec::Vec;

use super::{BYTES, Header, MAGIC, PAGES, Region, WRITTEN, make_printable};
use crate::ring::CAPACITY;

/// A region whose every byte is `fill`, as RAM holds after a cold boot or another program.
struct Memory(*mut Region);

impl Memory {
    fn filled(fill: u8) -> Self {
        let layout = Layout::new::<Region>();
        // SAFETY: the layout isn't empty; every byte is then initialized, and any bytes are a
        // valid `Region`, whose fields are integers.
        unsafe {
            let p = alloc(layout);
            assert!(!p.is_null());
            p.write_bytes(fill, layout.size());
            Self(p.cast())
        }
    }

    fn region(&mut self) -> &mut Region {
        // SAFETY: `filled` initialized the allocation, which only `self` references.
        unsafe { &mut *self.0 }
    }

    /// The byte at `offset` in the region's memory.
    fn byte(&mut self, offset: usize) -> u8 {
        // SAFETY: `offset` is within the region, which `filled` initialized.
        unsafe { self.0.cast::<u8>().add(offset).read() }
    }
}

impl Drop for Memory {
    fn drop(&mut self) {
        // SAFETY: `filled` allocated the pointer with this layout.
        unsafe { dealloc(self.0.cast(), Layout::new::<Region>()) };
    }
}

/// The whole log that `region` keeps, read from its oldest byte.
fn text(region: &Region) -> Vec<u8> {
    let mut out = vec![0; CAPACITY];
    let (_, _, length) = region.log().read(0, &mut out, 0);
    out.truncate(length);
    out
}

#[test]
fn the_magic_number_spells_hvpstlog() {
    assert_eq!(MAGIC, u64::from_le_bytes(*b"hvpstlog"));
}

#[test]
fn the_region_fits_its_pages() {
    assert!(size_of::<Region>() <= PAGES as usize * 4096);
    assert_eq!(size_of::<Header>(), BYTES);
    assert_eq!(WRITTEN, BYTES + CAPACITY);
}

#[test]
fn memory_that_hv_never_wrote_holds_no_boot() {
    for fill in [0x00, 0xa5, 0xff] {
        assert_eq!(Memory::filled(fill).region().boot(), None, "{fill:#x}");
    }
}

#[test]
fn a_restarted_region_names_its_boot_and_holds_no_log() {
    let mut memory = Memory::filled(0xa5);
    let region = memory.region();
    region.restart(7);
    assert_eq!(region.boot(), Some(7));
    assert_eq!(region.log().written(), 0);
    assert!(text(region).is_empty());
}

#[test]
fn any_changed_header_field_fails_the_check() {
    let changes: [fn(&mut Header); 5] = [
        |h| h.magic ^= 1,
        |h| h.version += 1,
        |h| h.pages -= 1,
        |h| h.boot += 1,
        |h| h.check ^= 1 << 63,
    ];
    for change in changes {
        let mut memory = Memory::filled(0);
        let region = memory.region();
        region.restart(3);
        change(&mut region.header);
        assert_eq!(region.boot(), None);
    }
}

#[test]
fn the_log_lies_where_the_offsets_say() {
    let mut memory = Memory::filled(0xa5);
    let region = memory.region();
    region.restart(1);
    region.write(b"hv: version 0.1.0\n");
    region.write(b"hv: error: panic\n");
    assert_eq!(region.boot(), Some(1));
    assert_eq!(text(region), b"hv: version 0.1.0\nhv: error: panic\n");
    assert_eq!(memory.byte(BYTES), b'h');
    let written: Vec<u8> = (0..8).map(|i| memory.byte(WRITTEN + i)).collect();
    assert_eq!(u64::from_le_bytes(written.try_into().unwrap()), 35);
}

#[test]
fn a_garbage_count_reads_only_the_rings_bytes() {
    let mut memory = Memory::filled(0xff);
    let region = memory.region();
    let mut out = vec![0; CAPACITY + 16];
    let (next, lost, length) = region.log().read(0, &mut out, 0);
    assert_eq!(length, CAPACITY);
    assert_eq!(next, u64::MAX);
    assert_eq!(lost, u64::MAX - CAPACITY as u64);
    assert!(out[..CAPACITY].iter().all(|&b| b == 0xff));
}

#[test]
fn printable_text_keeps_only_printable_ascii_and_line_breaks() {
    let mut text = *b"hv: ok\r\n\x1b[2Jx\x00\x7f\x80\xff~ \n";
    make_printable(&mut text);
    assert_eq!(&text, b"hv: ok?\n?[2Jx????~ \n");
}
