// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{State, state};

#[test]
fn reads_a_services_state() {
    let cases = [
        (
            "ActiveState=active\nFreezerState=running\nMainPID=42",
            "running",
            Some(42),
        ),
        (
            "MainPID=42\nActiveState=active\nFreezerState=frozen",
            "paused",
            Some(42),
        ),
        (
            "ActiveState=activating\nFreezerState=running\nMainPID=7",
            "starting",
            Some(7),
        ),
        (
            "ActiveState=deactivating\nFreezerState=running\nMainPID=7",
            "stopping",
            Some(7),
        ),
        (
            "ActiveState=failed\nFreezerState=running\nMainPID=0",
            "failed",
            None,
        ),
        (
            "ActiveState=inactive\nFreezerState=running\nMainPID=0",
            "stopped",
            None,
        ),
    ];
    for (block, expected, pid) in cases {
        let expected = State {
            state: expected,
            pid,
        };
        assert_eq!(state(block), expected, "{block}");
    }
}
