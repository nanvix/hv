// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::testing::TestMemory;

#[test]
fn read_u32_takes_the_half_of_the_word_that_holds_the_address() {
    let mut mem = TestMemory::default();
    mem.write(0x1000, 0x1122_3344_5566_7788);
    assert_eq!(read_u32(&mem, 0x1000), Some(0x5566_7788));
    assert_eq!(read_u32(&mem, 0x1004), Some(0x1122_3344));
}

#[test]
fn read_u8_is_little_endian() {
    let mut mem = TestMemory::default();
    mem.write(0x1000, 0x1122_3344_5566_7788);
    assert_eq!(read_u8(&mem, 0x1000), Some(0x88));
    assert_eq!(read_u8(&mem, 0x1003), Some(0x55));
    assert_eq!(read_u8(&mem, 0x1007), Some(0x11));
}

#[test]
fn reads_fail_where_the_word_is_unreadable() {
    let mut mem = TestMemory::default();
    mem.hide(0x2000);
    assert_eq!(read_u32(&mem, 0x2004), None);
    assert_eq!(read_u8(&mem, 0x2006), None);
    assert_eq!(read_u8(&mem, 0x2008), Some(0));
}
