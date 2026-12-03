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
            failure: None,
        };
        assert_eq!(state(block), expected, "{block}");
    }
}

#[test]
fn says_why_a_service_failed() {
    let failed = "ActiveState=failed\nFreezerState=running\nMainPID=0";
    let cases = [
        // OpenVMM's exit status when the guest resets.
        ("ExecMainCode=1\nExecMainStatus=3", Some("status 3")),
        // Killed by SIGKILL, and dumped after SIGSEGV.
        ("ExecMainCode=2\nExecMainStatus=9", Some("signal 9")),
        ("ExecMainCode=3\nExecMainStatus=11", Some("signal 11")),
        // A start that timed out, say, with the VMM's status 0.
        ("ExecMainCode=1\nExecMainStatus=0", None),
        ("ExecMainCode=0\nExecMainStatus=0", None),
    ];
    for (exit, failure) in cases {
        let block = format!("{failed}\n{exit}");
        assert_eq!(state(&block).failure.as_deref(), failure, "{block}");
    }
    let stopped =
        "ActiveState=inactive\nFreezerState=running\nMainPID=0\nExecMainCode=1\nExecMainStatus=3";
    assert_eq!(state(stopped).failure, None);
}
