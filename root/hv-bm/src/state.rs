// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The run's state, `HVRESULTS\state.json`: the runner's own record of where the run is, which it
//! rewrites at each milestone and before each reboot (docs/bare-metal.md, "The run's state").

use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};

use crate::{FORMAT, check_name, time};

/// Where an unattended run is.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct State {
    pub format: u32,
    /// The plan's run.
    pub run: String,
    /// When the run's first boot started.
    pub started: String,
    /// How many boots the run has had.
    pub boots: u32,
    /// The current step's index in the plan, its attempt, and the index of its next test.
    pub step: usize,
    pub attempt: u32,
    pub test: usize,
    /// How many times in a row the current test asked to run again after a reboot: 0, which the
    /// state leaves out, unless it did.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub again: u32,
    /// When the current attempt's first boot started, which its timeout counts from.
    pub step_started: Option<String>,
    /// The current attempt's boots so far.
    pub step_boots: Vec<u32>,
    pub status: Status,
    /// One entry per finished step.
    pub results: Vec<StepResult>,
    /// Why the run ended, once it has.
    pub end: Option<End>,
}

/// The current step's progress.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum Status {
    /// Its boot started.
    Launched,
    /// Its OS came up: native Linux, or the root under hv.
    Up,
    Done,
    Failed,
    Timeout,
    /// The platform's watchdog reset the machine.
    Hung,
}

/// A finished step.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct StepResult {
    pub step: String,
    pub result: Outcome,
    /// Its last attempt's boots.
    pub boots: Vec<u32>,
    /// Its first error line.
    pub reason: Option<String>,
}

/// How a step ended.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum Outcome {
    Passed,
    Failed,
    Timeout,
    Hung,
    /// The run ended before the step.
    Skipped,
}

/// Why the run ended.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
pub enum End {
    PlanDone,
    Budget,
    MaxBoots,
    /// A step with `on_failure = "stop"` failed.
    Stopped,
    BadPlan,
    BadState,
}

impl State {
    /// A new run's state, at its first boot, which started at `now`, in seconds since the Unix
    /// epoch.
    pub fn new(run: &str, now: u64) -> Self {
        Self {
            format: FORMAT,
            run: run.to_owned(),
            started: time::format(now),
            boots: 0,
            step: 0,
            attempt: 0,
            test: 0,
            again: 0,
            step_started: None,
            step_boots: Vec::new(),
            status: Status::Done,
            results: Vec::new(),
            end: None,
        }
    }

    /// Parses a state and checks it.
    pub fn parse(text: &str) -> Result<Self> {
        let state: Self = serde_json::from_str(text)?;
        ensure!(
            state.format == FORMAT,
            "the state's format is {}, and this runner reads {FORMAT}",
            state.format
        );
        check_name("run", &state.run)?;
        for result in &state.results {
            check_name("step", &result.step)?;
        }
        for (what, value) in [
            ("started", Some(&state.started)),
            ("step_started", state.step_started.as_ref()),
        ] {
            if let Some(value) = value {
                ensure!(
                    time::parse(value).is_some(),
                    "{what} isn't an RFC 3339 time in UTC: {value:?}"
                );
            }
        }
        Ok(state)
    }

    /// The state as `state.json` holds it.
    pub fn to_json(&self) -> String {
        let mut text = serde_json::to_string_pretty(self).expect("a state serializes");
        text.push('\n');
        text
    }
}

fn is_zero(value: &u32) -> bool {
    *value == 0
}

#[cfg(test)]
mod tests;
