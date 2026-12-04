// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::hypercall::PAGE_SIZE;

use super::{Page, read_u16, read_u32, read_u64, write_u64};

#[test]
fn reads_little_endian_fields() {
    let mut page: Page = [0; PAGE_SIZE];
    page[8..16].copy_from_slice(&0x0123_4567_89ab_cdef_u64.to_le_bytes());
    assert_eq!(read_u64(&page, 8), 0x0123_4567_89ab_cdef);
    assert_eq!(read_u32(&page, 12), 0x0123_4567);
    assert_eq!(read_u16(&page, 8), 0xcdef);
    assert_eq!(read_u64(&page, PAGE_SIZE - 8), 0);
}

#[test]
fn writes_an_element_and_nothing_else() {
    let mut page: Page = [0xaa; PAGE_SIZE];
    write_u64(&mut page, PAGE_SIZE - 8, 0x1122_3344_5566_7788);
    assert_eq!(
        &page[PAGE_SIZE - 8..],
        &0x1122_3344_5566_7788_u64.to_le_bytes()
    );
    assert!(page[..PAGE_SIZE - 8].iter().all(|&b| b == 0xaa));
    assert_eq!(read_u64(&page, PAGE_SIZE - 8), 0x1122_3344_5566_7788);
}
