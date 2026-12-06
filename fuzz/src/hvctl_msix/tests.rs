// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Access, Input, Step, run};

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
        let steps = accesses.into_iter().map(Step::Access).collect();
        run(Input {
            entries,
            cpus: Vec::new(),
            steps,
        });
    }
}

/// hv's raises and flushes, with the root's vCPUs 0, 2, and 6. Entry 1, raised before Linux
/// unmasks it, waits until a flush with the gates open, and then goes to CPU 2 with vector 21h.
/// Entry 2, raised once nothing masks it, goes at once. Entry 1, raised during an affinity move,
/// goes to its new CPU with its new vector. A level-triggered message is dropped, and an entry past
/// N is ignored. With an ID twice, the root has no vCPUs to send to.
#[test]
fn raises_and_flushes_send_the_rules_messages() {
    let write = |offset: u16, value: u64| Step::Access(access(offset, 4, Some(value)));
    let mut steps = vec![Step::Raise { k: 1, open: false }];
    for (k, id) in [(0u16, 0u64), (1, 2), (2, 6)] {
        steps.push(write(16 * k, 0xfee0_0000 | id << 12));
        steps.push(write(16 * k + 8, 0x20 + u64::from(k)));
        steps.push(write(16 * k + 12, 0));
    }
    steps.extend([
        Step::Flush { open: false },
        Step::Flush { open: true },
        Step::Raise { k: 2, open: true },
        write(28, 1),
        Step::Raise { k: 1, open: true },
        write(16, 0xfee0_6000),
        write(24, 0x41),
        write(28, 0),
        Step::Flush { open: true },
        write(8, 0x8031),
        Step::Raise { k: 0, open: true },
        Step::Raise { k: 3, open: true },
        Step::Raise {
            k: 255,
            open: false,
        },
    ]);
    let cpus = vec![Some(0), Some(2), Some(6)];
    run(Input {
        entries: 3,
        cpus,
        steps,
    });
    let steps = vec![
        write(0, 0xfee0_1000),
        write(8, 0x30),
        write(12, 0),
        Step::Raise { k: 0, open: true },
    ];
    run(Input {
        entries: 1,
        cpus: vec![Some(1), Some(1)],
        steps,
    });
}
