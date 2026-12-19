// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partitions' systemd services, `hv-partition@<name>.service`, their drop-ins, and their
//! journal.

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::Path;
use std::process::{self, Command, Stdio};

use anyhow::{Context, Result, ensure};

use crate::vmm::RESET_STATUS;

/// Where systemd reads the services' drop-ins, `hv-partition@<name>.service.d`.
pub const UNITS: &str = "/etc/systemd/system";

/// The drop-in that hvctl writes, in a service's drop-in directory.
const DROP_IN: &str = "hvctl.conf";

/// The service that runs the partition `name`.
pub fn unit(name: &str) -> String {
    format!("hv-partition@{name}.service")
}

/// Runs `systemctl` with `args`.
pub fn systemctl(args: &[&str]) -> Result<()> {
    let status =
        (Command::new("systemctl").args(args).status()).context("failed to run systemctl")?;
    ensure!(
        status.success(),
        "systemctl {} failed ({status})",
        args.join(" ")
    );
    Ok(())
}

/// Clears the partition `name`'s service before a start on request (`systemctl reset-failed`): its
/// failed state, and its start limit and restart count, which a stop leaves too, as one while the
/// service waits to restart does. So the start isn't refused at a limit meant for restarts, and its
/// restarts count from zero. systemd refuses to reset a service that it has unloaded, which keeps
/// none of that, so only a `failed` service's reset must succeed: systemd keeps those loaded.
pub fn reset_failed(name: &str, failed: bool) -> Result<()> {
    let service = unit(name);
    if failed {
        return systemctl(&["reset-failed", &service]);
    }
    // Quiet: systemctl's complaint about an unloaded service would only be noise.
    let _ = (Command::new("systemctl").args(["reset-failed", &service]))
        .stderr(Stdio::null())
        .status();
    Ok(())
}

/// How long systemd waits before it restarts a partition's service after a guest's reset, in
/// seconds (hvctl's drop-in, `RestartSec`).
const RESTART_SEC: u64 = 1;

/// The drop-in through which a partition's service starts the partition again when the guest
/// resets (`on_reset = "restart"`). systemd restarts the service when the VMM exits with
/// `RESET_STATUS`, whatever `Restart=` says, and counts every start within an hour, the one that
/// was asked for and each restart, against a burst of `restarts + 1`. So a reset loop that begins
/// right after a requested start gets `restarts` restarts, and one that begins more than an hour
/// later one more. Past the burst, systemd refuses the restart, and the service fails, keeping its
/// last run's result (`state`).
pub fn restart_drop_in(restarts: u32) -> String {
    format!(
        "# hvctl writes this file from the partition's manifest: on_reset = \"restart\".\n\
         [Unit]\n\
         StartLimitIntervalSec=1h\n\
         StartLimitBurst={}\n\
         \n\
         [Service]\n\
         RestartForceExitStatus={RESET_STATUS}\n\
         RestartSec={RESTART_SEC}s\n",
        restarts + 1,
    )
}

/// Makes the partition `name`'s drop-in in `units` hold `text`, or removes it for `None`, and says
/// whether that changed it: systemd then needs a `daemon-reload`, and only then.
pub fn set_drop_in(units: &Path, name: &str, text: Option<&str>) -> Result<bool> {
    let dir = units.join(format!("{}.d", unit(name)));
    let path = dir.join(DROP_IN);
    let current = match fs::read_to_string(&path) {
        Ok(current) => Some(current),
        Err(error) if error.kind() == io::ErrorKind::NotFound => None,
        Err(error) => {
            return Err(error).with_context(|| format!("failed to read {}", path.display()));
        }
    };
    if current.as_deref() == text {
        return Ok(false);
    }
    if let Some(text) = text {
        fs::create_dir_all(&dir).with_context(|| format!("failed to create {}", dir.display()))?;
        // Written whole: a new file gets the text, and a rename publishes it.
        let temporary = dir.join(format!("{DROP_IN}.{}", process::id()));
        fs::write(&temporary, text)
            .and_then(|()| fs::rename(&temporary, &path))
            .with_context(|| format!("failed to write {}", path.display()))?;
    } else {
        fs::remove_file(&path).with_context(|| format!("failed to remove {}", path.display()))?;
        // The directory goes too, unless it holds someone else's drop-ins.
        fs::remove_dir(&dir).ok();
    }
    Ok(true)
}

/// Whether systemd's copy of the partition `name`'s service differs from its files, its drop-ins'
/// included, as when hvctl changed its drop-in but the reload that followed failed, or never ran.
pub fn needs_reload(name: &str) -> Result<bool> {
    let output = Command::new("systemctl")
        .args([
            "show",
            "--property",
            "NeedDaemonReload",
            "--value",
            &unit(name),
        ])
        .stderr(Stdio::inherit())
        .output()
        .context("failed to run systemctl show")?;
    ensure!(
        output.status.success(),
        "systemctl show failed ({})",
        output.status
    );
    Ok(String::from_utf8_lossy(&output.stdout).trim() == "yes")
}

/// The state of a partition's service, as `hvctl list` shows it.
#[derive(Debug, PartialEq, Eq)]
pub struct State {
    /// `running`, `paused`, `starting`, `restarting`, `stopping`, `stopped`, or `failed`.
    pub state: &'static str,
    /// The VMM's process, while it runs.
    pub pid: Option<u32>,
    /// Why a failed service failed: the VMM's exit status, such as OpenVMM's when the guest
    /// resets or triple-faults (`vmm::RESET_STATUS`, `CRASH_STATUS`), or the signal that killed it,
    /// and the restart limit, if the service reached it.
    pub failure: Option<String>,
    /// How many times systemd restarted the service since it last started it on request.
    pub restarts: u32,
}

/// The properties that the services' states come from.
const PROPERTIES: &str = concat!(
    "ActiveState,SubState,FreezerState,MainPID,ExecMainCode,ExecMainStatus,Result,NRestarts,",
    "RestartForceExitStatus,ExecMainExitTimestampMonotonic,InactiveEnterTimestampMonotonic",
);

/// The states of the partitions `names`.
pub fn states(names: &[String]) -> Result<Vec<State>> {
    if names.is_empty() {
        return Ok(Vec::new());
    }
    let mut show = Command::new("systemctl");
    show.args(["show", "--property", PROPERTIES]);
    show.args(names.iter().map(|name| unit(name)));
    // Only the properties are captured: systemctl's diagnostics go to hvctl's stderr.
    show.stderr(Stdio::inherit());
    let output = show.output().context("failed to run systemctl show")?;
    ensure!(
        output.status.success(),
        "systemctl show failed ({})",
        output.status
    );
    let states: Vec<_> = (String::from_utf8_lossy(&output.stdout).split("\n\n"))
        .filter(|block| !block.trim().is_empty())
        .map(state)
        .collect();
    ensure!(
        states.len() == names.len(),
        "systemctl show skipped a service"
    );
    Ok(states)
}

/// A service's state, from its block of `systemctl show` output.
fn state(block: &str) -> State {
    let properties: BTreeMap<_, _> = block
        .lines()
        .filter_map(|line| line.split_once('='))
        .collect();
    let property = |name| properties.get(name).copied().unwrap_or_default();
    let state = match (property("ActiveState"), property("FreezerState")) {
        ("active" | "reloading", "frozen" | "freezing") => "paused",
        ("active" | "reloading", _) => "running",
        // systemd waits `RestartSec` before it restarts the service, in the substate
        // `auto-restart`, or `auto-restart-queued` once the restart's job waits.
        ("activating", _) if property("SubState").starts_with("auto-restart") => "restarting",
        ("activating", _) => "starting",
        ("deactivating", _) => "stopping",
        ("failed", _) => "failed",
        _ => "stopped",
    };
    let pid = property("MainPID").parse().ok().filter(|&pid| pid != 0);
    // ExecMainCode is the main process's si_code: CLD_EXITED (1), CLD_KILLED (2), or CLD_DUMPED (3).
    let mut failure = match (state, property("ExecMainCode"), property("ExecMainStatus")) {
        ("failed", "1", status) if status != "0" => Some(format!("status {status}")),
        ("failed", "2" | "3", signal) => Some(format!("signal {signal}")),
        _ => None,
    };
    let mut restarts: u32 = property("NRestarts").parse().unwrap_or_default();
    let reset = property("ExecMainCode") == "1"
        && property("ExecMainStatus").parse::<u8>() == Ok(RESET_STATUS);
    // systemd tests the start limit before a start resets the service's result, and a failure
    // replaces only a success, so a restart that the limit refuses leaves its run's result: after a
    // guest's reset, `exit-code`, as `start-limit-hit` only follows a run that succeeded. A service
    // that restarts on the reset status (hvctl's drop-in) had its restart refused if it failed with
    // it, rather than just before its restart (`failed-before-auto-restart`), after systemd counted
    // a restart, and a restart delay after its run ended: a stop that was pending as the guest
    // reset fails it at once. Only a restart that systemd couldn't queue reads as the limit too.
    let restarts_on_reset = (property("RestartForceExitStatus").split_whitespace())
        .any(|status| status.parse::<u8>() == Ok(RESET_STATUS));
    let microseconds = |name| property(name).parse::<u64>().unwrap_or_default();
    let delay = microseconds("InactiveEnterTimestampMonotonic")
        .saturating_sub(microseconds("ExecMainExitTimestampMonotonic"));
    let refused = reset
        && restarts_on_reset
        && property("SubState") == "failed"
        && restarts > 0
        && delay >= RESTART_SEC * 1_000_000 / 2;
    if state == "failed" && (property("Result") == "start-limit-hit" || refused) {
        let limit = "restart limit";
        failure = Some(failure.map_or_else(|| limit.into(), |why| format!("{why}, {limit}")));
        // systemd counts a restart once it schedules it, before the limit refuses its start: after
        // a guest's reset, which always schedules one, the count includes a restart that never ran.
        // hvctl's own starts clear the limit first (`reset_failed`), so only a restart meets it.
        if reset {
            restarts = restarts.saturating_sub(1);
        }
    }
    State {
        state,
        pid,
        failure,
        restarts,
    }
}

#[cfg(test)]
mod tests;
