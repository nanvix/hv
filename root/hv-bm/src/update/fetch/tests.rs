// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::io::Cursor;

use super::copy_limited;

#[test]
fn copies_stop_past_their_limit_before_writing_it() {
    let mut out = Vec::new();
    let (size, sha256) = copy_limited(&mut Cursor::new(b"abc"), &mut out, 3).unwrap();
    assert_eq!((size, out.as_slice()), (3, b"abc".as_slice()));
    // FIPS 180-2's first example.
    let abc = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    assert_eq!(sha256, abc);
    let mut out = Vec::new();
    let big = vec![7; 100_000];
    assert!(copy_limited(&mut Cursor::new(&big), &mut out, 99_999).is_err());
    assert!(out.len() <= 99_999, "{}", out.len());
}
