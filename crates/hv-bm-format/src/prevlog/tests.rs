// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::{ptr, slice};

use hv_console::persist::{self, Region};
use hv_console::ring;

use super::*;

/// A region as hv-console lays it out, whose ring held `stale` before boot `boot` started it over
/// and wrote `log`.
fn region(boot: u64, stale: u8, log: &[u8]) -> Vec<u8> {
    // SAFETY: a region is integers and byte arrays, of which zeroes are valid.
    let mut region: Box<Region> = unsafe { Box::new_zeroed().assume_init() };
    // SAFETY: as above; the bytes are the region's own, which nothing else references.
    let bytes = |region: &mut Region| unsafe {
        slice::from_raw_parts_mut(ptr::from_mut(region).cast::<u8>(), size_of::<Region>())
    };
    bytes(&mut region)[HEADER..HEADER + CAPACITY].fill(stale);
    region.restart(boot);
    region.write(log);
    bytes(&mut region).to_vec()
}

#[test]
fn has_hv_consoles_layout() {
    assert_eq!(
        (MAGIC, VERSION, PAGES),
        (persist::MAGIC, persist::VERSION, persist::PAGES)
    );
    assert_eq!((HEADER, CAPACITY), (persist::BYTES, ring::CAPACITY));
    assert_eq!(
        (HEADER + CAPACITY, SIZE),
        (persist::WRITTEN, size_of::<Region>())
    );
}

#[test]
fn reads_the_log_in_stream_order() {
    let bytes = region(5, b'?', b"hv: one\nhv: two\n");
    let log = Prevlog::parse(&bytes).unwrap();
    assert_eq!((log.boot, log.written), (5, 16));
    assert_eq!(log.text(), (&b"hv: one\nhv: two\n"[..], &b""[..]));
    assert_eq!(format!("{log:?}"), "Prevlog { boot: 5, written: 16, .. }");

    let stream: Vec<u8> = (0..CAPACITY + 10).map(|i| (i % 251) as u8).collect();
    let bytes = region(6, 0, &stream);
    let log = Prevlog::parse(&bytes).unwrap();
    let (older, newer) = log.text();
    assert_eq!([older, newer].concat(), stream[10..]);
    assert_eq!(older.len(), CAPACITY - 10);
}

#[test]
fn refuses_a_region_whose_header_does_not_check_out() {
    let good = region(7, 0, b"log");
    assert!(Prevlog::parse(&good[..SIZE - 1]).is_none());
    for at in [0, 8, 12, 16, 24] {
        let mut bad = good.clone();
        bad[at] ^= 1;
        assert!(Prevlog::parse(&bad).is_none(), "byte {at}");
    }
}

#[test]
fn copies_only_what_the_log_wrote() {
    let bytes = region(8, b'#', b"hv: written\n");
    let mut out = vec![0xff; SIZE + 1];
    assert!(copy(&bytes, &mut out));
    assert_eq!(out[..HEADER + 12], bytes[..HEADER + 12]);
    assert!(out[HEADER + 12..HEADER + CAPACITY].iter().all(|&b| b == 0));
    assert_eq!(out[HEADER + CAPACITY..SIZE], bytes[HEADER + CAPACITY..]);
    assert_eq!(out[SIZE], 0xff);

    let mut bad = bytes.clone();
    bad[0] ^= 1;
    assert!(!copy(&bad, &mut out));
    assert!(!copy(&bytes, &mut out[..SIZE - 1]));
}

#[test]
fn shows_text_by_hvs_rule() {
    let mut shown: Vec<u8> = (0..=u8::MAX).collect();
    persist::make_printable(&mut shown);
    assert_eq!((0..=u8::MAX).map(printable).collect::<Vec<_>>(), shown);
}
