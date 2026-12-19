// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Input, Step, run};

/// An access of `size` bytes at `offset` in the ECAM range (if `ecam`) or the window, a write of
/// `value` if it's set.
fn access(ecam: bool, offset: u32, size: u8, value: Option<u64>) -> Step {
    Step::Access {
        ecam,
        offset,
        size,
        value,
    }
}

/// The rules hold on refused reads and writes in both ranges, on Linux's enable of Memory Space and
/// MSI-X, an entry written and raised through the window, and writes and reads where nothing
/// decodes: another function, and the window once BAR0 moves, or once Memory Space Enable is
/// clear, whose table is unchanged when the window decodes again. They hold too with both ranges
/// at the top of the address space, where they overlap until the target moves the window.
#[test]
fn the_rules_hold_on_fixed_inputs() {
    let refused = [
        (true, 0, 8),
        (true, 0, 3),
        (true, 1, 2),
        (true, 2, 4),
        (false, 0, 1),
        (false, 0, 2),
        (false, 2, 4),
        (false, 4, 8),
    ];
    let mut steps: Vec<Step> = refused
        .iter()
        .flat_map(|&(e, o, s)| [access(e, o, s, None), access(e, o, s, Some(u64::MAX))])
        .collect();
    steps.extend([
        access(true, 0x04, 2, Some(0x6)),
        access(true, 0x42, 2, Some(0x8000)),
        access(false, 0, 4, Some(0xfee0_0000)),
        access(false, 8, 4, Some(0x30)),
        access(false, 12, 4, Some(0)),
        Step::Raise(0),
        access(true, 0x1000, 4, Some(u64::MAX)),
        access(true, 0xf_f000, 4, None),
        access(true, 0x10, 4, Some(0)),
        access(false, 12, 4, Some(1)),
        access(false, 0x1000, 8, None),
        access(true, 0x10, 4, Some(0x7ffe_c000)),
        access(true, 0x04, 2, Some(0x4)),
        access(false, 8, 8, Some(u64::MAX)),
        access(true, 0x04, 2, Some(0x6)),
        Step::Raise(0),
    ]);
    run(Input {
        ecam: 0xe010_0000,
        window: 0x7ffe_c000,
        entries: 3,
        cpus: vec![Some(0)],
        steps,
    });
    run(Input {
        ecam: u64::MAX,
        window: u64::MAX,
        entries: 255,
        cpus: Vec::new(),
        steps: vec![
            access(false, 0x1ff8, 8, None),
            access(true, 0xf_fffc, 4, None),
        ],
    });
}
