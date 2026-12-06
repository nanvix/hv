// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;
use std::path::PathBuf;
use std::process;

use super::{State, restart_drop_in, set_drop_in, state};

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
            restarts: 0,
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

#[test]
fn says_a_service_restarts_and_how_often_it_did() {
    let cases = [
        (
            "ActiveState=activating\nSubState=auto-restart\nNRestarts=2",
            "restarting",
            2,
        ),
        (
            "ActiveState=activating\nSubState=auto-restart-queued\nNRestarts=3",
            "restarting",
            3,
        ),
        (
            "ActiveState=activating\nSubState=start\nNRestarts=0",
            "starting",
            0,
        ),
        (
            "ActiveState=active\nSubState=running\nMainPID=9\nNRestarts=1",
            "running",
            1,
        ),
    ];
    for (block, expected, restarts) in cases {
        let state = state(block);
        assert_eq!(
            (state.state, state.restarts),
            (expected, restarts),
            "{block}"
        );
    }
}

#[test]
fn says_a_service_reached_its_restart_limit() {
    let failed = "ActiveState=failed\nMainPID=0\nResult=start-limit-hit";
    // After the guest's 6th reset, the limit refused the 6th restart, which systemd counted.
    let reset = state(&format!(
        "{failed}\nNRestarts=6\nExecMainCode=1\nExecMainStatus=3"
    ));
    assert_eq!(reset.failure.as_deref(), Some("status 3, restart limit"));
    assert_eq!(reset.restarts, 5);
    // A start on request that the limit refused, after a stop, counts no restart.
    let stopped = state(&format!(
        "{failed}\nNRestarts=2\nExecMainCode=2\nExecMainStatus=15"
    ));
    assert_eq!(stopped.failure.as_deref(), Some("signal 15, restart limit"));
    assert_eq!(stopped.restarts, 2);
    assert_eq!(state(failed).failure.as_deref(), Some("restart limit"));
    // A stop while the service waited to restart after a reset cancels the restart before systemd
    // counts it: the service ends stopped, with the restarts that ran, which `hvctl start` clears,
    // with the limit.
    let cancelled = state("ActiveState=inactive\nNRestarts=2\nExecMainCode=1\nExecMainStatus=3");
    assert_eq!(
        (cancelled.state, cancelled.failure, cancelled.restarts),
        ("stopped", None, 2)
    );
}

#[test]
fn says_a_refused_restart_that_kept_its_runs_result_reached_the_limit() {
    // As systemd leaves a service whose restart the limit refused after the guest's 3rd reset, a
    // restart delay after the run ended (child-restart's lane trial 47697529547).
    let run = "ActiveState=failed\nResult=exit-code\nExecMainCode=1\nExecMainStatus=3\n\
               ExecMainExitTimestampMonotonic=20867183";
    let refused = state(&format!(
        "{run}\nSubState=failed\nNRestarts=3\nRestartForceExitStatus=3\n\
         InactiveEnterTimestampMonotonic=21887133"
    ));
    assert_eq!(
        (refused.failure.as_deref(), refused.restarts),
        (Some("status 3, restart limit"), 2)
    );
    // Just before its restart, a service is failed only for a moment.
    let restarting = state(&format!(
        "{run}\nSubState=failed-before-auto-restart\nNRestarts=1\nRestartForceExitStatus=3\n\
         InactiveEnterTimestampMonotonic=20868066"
    ));
    assert_eq!(
        (restarting.failure.as_deref(), restarting.restarts),
        (Some("status 3"), 1)
    );
    // Without hvctl's drop-in, a reset just ends the service.
    let once = state(&format!("{run}\nSubState=failed\nRestartForceExitStatus="));
    assert_eq!(once.failure.as_deref(), Some("status 3"));
    // A stop that was pending as the guest reset skips the restart, uncounted, and fails the
    // service at once, in its first run or after restarts.
    for restarts in [0, 2] {
        let stopped = state(&format!(
            "{run}\nSubState=failed\nNRestarts={restarts}\nRestartForceExitStatus=3\n\
             InactiveEnterTimestampMonotonic=20868066"
        ));
        assert_eq!(
            (stopped.failure.as_deref(), stopped.restarts),
            (Some("status 3"), restarts)
        );
    }
}

#[test]
fn writes_the_restart_drop_in() {
    let expected = "# hvctl writes this file from the partition's manifest: on_reset = \"restart\".\n\
                    [Unit]\n\
                    StartLimitIntervalSec=1h\n\
                    StartLimitBurst=6\n\
                    \n\
                    [Service]\n\
                    RestartForceExitStatus=3\n\
                    RestartSec=1s\n";
    assert_eq!(restart_drop_in(5), expected);
}

/// A fresh directory for a test's drop-ins.
fn units(test: &str) -> PathBuf {
    let units = std::env::temp_dir().join(format!("hvctl-{test}-{}", process::id()));
    fs::remove_dir_all(&units).ok();
    units
}

#[test]
fn reloads_systemd_only_when_the_drop_in_changes() {
    let units = units("drop-in");
    let dir = units.join("hv-partition@win.service.d");
    let path = dir.join("hvctl.conf");
    let (five, two) = (restart_drop_in(5), restart_drop_in(2));
    assert!(set_drop_in(&units, "win", Some(&five)).unwrap());
    assert_eq!(fs::read_to_string(&path).unwrap(), five);
    assert!(!set_drop_in(&units, "win", Some(&five)).unwrap());
    assert!(set_drop_in(&units, "win", Some(&two)).unwrap());
    assert_eq!(fs::read_to_string(&path).unwrap(), two);
    assert!(set_drop_in(&units, "win", None).unwrap());
    assert!(!dir.exists());
    assert!(!set_drop_in(&units, "win", None).unwrap());
    // Someone else's drop-in keeps the directory.
    assert!(set_drop_in(&units, "win", Some(&five)).unwrap());
    fs::write(dir.join("local.conf"), "[Service]\n").unwrap();
    assert!(set_drop_in(&units, "win", None).unwrap());
    assert!(dir.join("local.conf").exists() && !path.exists());
    fs::remove_dir_all(&units).unwrap();
}
