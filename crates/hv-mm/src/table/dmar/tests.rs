// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn a_units_size_field_gives_its_registers_bytes() {
    assert_eq!(register_bytes(0), 0x1000);
    assert_eq!(register_bytes(2), 0x4000);
    assert_eq!(register_bytes(0xf), 0x800_0000);
    assert_eq!(register_bytes(0xf2), 0x4000);
}

#[test]
fn a_window_takes_every_frame_that_its_bytes_touch() {
    let rmrr = |base, last| Rmrr { base, last }.frames();
    assert_eq!(rmrr(0x1000, 0x1fff), Some(Range { start: 1, pages: 1 }));
    assert_eq!(rmrr(0x1800, 0x2800), Some(Range { start: 1, pages: 2 }));
    assert_eq!(rmrr(0x1800, 0x1800), Some(Range { start: 1, pages: 1 }));
    assert_eq!(
        rmrr(u64::MAX, u64::MAX),
        Some(Range {
            start: 0xf_ffff_ffff_ffff,
            pages: 1
        })
    );
    assert_eq!(rmrr(0x2000, 0x1fff), None);
    let unit = |base, size| Unit { base, size }.frames();
    assert_eq!(
        unit(0xfed9_0000, 0),
        Some(Range {
            start: 0xfed90,
            pages: 1
        })
    );
    assert_eq!(
        unit(0xfed9_0800, 1),
        Some(Range {
            start: 0xfed90,
            pages: 3
        })
    );
    assert_eq!(
        unit(0xffff_ffff_ffff_f000, 0),
        Some(Range {
            start: 0xf_ffff_ffff_ffff,
            pages: 1
        })
    );
    assert_eq!(unit(0xffff_ffff_ffff_f001, 0), None);
}
