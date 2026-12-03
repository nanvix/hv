// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec;

use super::{read_u16, read_u32, read_u64, write_u8, write_u16, write_u32, write_u64};

#[test]
fn reads_back_what_it_writes_and_nothing_else_changes() {
    let mut b = vec![0xaa; 32];
    write_u8(&mut b, 1, 0x5a);
    write_u16(&mut b, 2, 0x1234);
    write_u32(&mut b, 4, 0x89ab_cdef);
    write_u64(&mut b, 8, 0x0123_4567_89ab_cdef);
    assert_eq!(b[1], 0x5a);
    assert_eq!(read_u16(&b, 2), 0x1234);
    assert_eq!(read_u32(&b, 4), 0x89ab_cdef);
    assert_eq!(read_u64(&b, 8), 0x0123_4567_89ab_cdef);
    assert_eq!(&b[2..4], &[0x34, 0x12]);
    assert_eq!(b[0], 0xaa);
    assert!(b[16..].iter().all(|&x| x == 0xaa));
}
