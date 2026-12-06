// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Access, Input, run};

/// A write of `value`, `size` bytes at `offset`, or a read if `value` is `None`.
fn access(offset: u16, size: u8, value: Option<u64>) -> Access {
    Access {
        write: value.is_some(),
        offset,
        // `run` takes the size modulo 4, as an index into 1, 2, 4, and 8.
        size: match size {
            1 => 0,
            2 => 1,
            4 => 2,
            _ => 3,
        },
        value: value.unwrap_or(0),
    }
}

/// The table holds on reset; on Linux's MSI-X setup, then an affinity move; on all ones at every
/// doubleword, as 4 and 8 bytes; and with the largest table, on its last entry, past it, on the
/// PBA, and on refused accesses: of 1 and 2 bytes, misaligned, and across the table's page and the
/// PBA's.
#[test]
fn the_table_holds_on_fixed_inputs() {
    let mut linux = Vec::new();
    for k in 0..4u16 {
        let (e, k) = (16 * k, u64::from(k));
        linux.extend([
            access(e + 12, 4, None),
            access(e, 4, Some(0xfee0_0000 | k << 12)),
            access(e + 4, 4, Some(0)),
        ]);
        linux.extend([access(e + 8, 4, Some(0x20 + k)), access(e + 8, 4, None)]);
    }
    linux.extend((0..4).map(|k| access(16 * k + 12, 4, Some(1))));
    linux.extend((0..4).map(|k| access(16 * k + 12, 4, Some(0))));
    linux.extend([access(28, 4, Some(1)), access(16, 8, Some(0xfee0_3000))]);
    linux.extend([access(24, 8, Some(0x41)), access(16, 8, None)]);
    let largest = vec![
        access(0xfe8, 8, Some(u64::MAX)),
        access(0xff0, 8, Some(u64::MAX)),
        access(0x1000, 8, Some(u64::MAX)),
        access(0x1, 1, Some(0xff)),
        access(0x2, 2, Some(0xffff)),
        access(0xffe, 4, Some(u64::MAX)),
        access(0xffc, 8, Some(u64::MAX)),
        access(0xfe8, 8, None),
    ];
    // A run takes 128 accesses at most: all ones at 64 doublewords, as 4 and 8 bytes, per input.
    let ones = (0..0x2000u16).step_by(256).map(|start| {
        let (offsets, all) = ((start..start + 256).step_by(4), Some(u64::MAX));
        (
            4,
            offsets
                .flat_map(|o| [access(o, 4, all), access(o, 8, all)])
                .collect(),
        )
    });
    let inputs = [(4, Vec::new()), (4, linux), (255, largest)];
    for (entries, accesses) in inputs.into_iter().chain(ones) {
        run(Input { entries, accesses });
    }
}
