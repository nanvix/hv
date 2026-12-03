// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partitions' systemd services, `hv-partition@<name>.service`, and their journal.

use std::collections::BTreeMap;
use std::process::{Command, Stdio};

use anyhow::{Context, Result, ensure};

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

/// The state of a partition's service, as `hvctl list` shows it.
#[derive(Debug, PartialEq, Eq)]
pub struct State {
    /// `running`, `paused`, `starting`, `stopping`, `stopped`, or `failed`.
    pub state: &'static str,
    /// The VMM's process, while it runs.
    pub pid: Option<u32>,
}

/// The properties that the services' states come from.
const PROPERTIES: &str = "ActiveState,FreezerState,MainPID";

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
        ("activating", _) => "starting",
        ("deactivating", _) => "stopping",
        ("failed", _) => "failed",
        _ => "stopped",
    };
    let pid = property("MainPID").parse().ok().filter(|&pid| pid != 0);
    State { state, pid }
}

#[cfg(test)]
mod tests;
