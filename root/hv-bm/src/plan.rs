// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The plan, `HVRESULTS\plan.toml`: the steps of an unattended run, each one or more boots in one
//! stage, and the run's limits (docs/bare-metal.md, "The plan").

use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};

use crate::{FORMAT, check_name};

/// The test that powers the machine off, which ends the run.
pub const POWEROFF: &str = "poweroff";

/// An unattended run's plan.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Plan {
    pub format: u32,
    /// The run's name, which names its bundle.
    pub run: String,
    /// The run's limits: once either is spent, the run ends, and the steps left are skipped.
    pub budget_minutes: u32,
    pub max_boots: u32,
    #[serde(default)]
    pub upload: Upload,
    /// Whether the run's power-off leaves Wake-on-LAN armed on every wired NIC, for a stick that
    /// updates itself.
    #[serde(default)]
    pub wake_on_lan: bool,
    /// After how many minutes the RTC powers the machine on again, for a stick that updates
    /// itself.
    pub rtc_wake_minutes: Option<u32>,
    #[serde(rename = "step")]
    pub steps: Vec<Step>,
}

/// What the runner does with the bundle at the run's end, besides keeping it on the stick.
#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum Upload {
    #[default]
    None,
    /// PUT it to the URL in `HVRESULTS\upload.conf`.
    Https,
}

/// One step of the plan: one or more boots in its stage, which run its tests in order.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Step {
    pub name: String,
    pub stage: Stage,
    /// For an `hv` step: the build of hv that it boots, in `\EFI\hv\v\<variant>\`.
    pub variant: Option<String>,
    /// The tests that run once the step's OS is up. A test that reboots (`reboot`) splits the step
    /// across boots, and `poweroff` ends the run.
    #[serde(default)]
    pub tests: Vec<String>,
    /// From the attempt's first boot to its end, across its boots.
    pub timeout_minutes: u32,
    #[serde(default)]
    pub on_failure: OnFailure,
    /// How many more times a failed step runs.
    #[serde(default)]
    pub retries: u32,
    #[serde(default)]
    pub expect: Expect,
}

/// How a step's boots start: Linux natively, or hv with the root.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum Stage {
    Native,
    Hv,
}

/// What the run does after a step fails.
#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum OnFailure {
    /// The next step.
    #[default]
    Continue,
    /// End the run.
    Stop,
}

/// What passes a step.
#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
pub enum Expect {
    /// Its OS comes up, and its tests pass.
    #[default]
    Up,
    /// hv refuses to start.
    Refusal,
    /// hv stops on a fatal error on the variant's first boot, and its second boot replays the first
    /// one's log and comes up.
    PanicThenReplay,
}

impl Plan {
    /// Parses a plan and checks it.
    pub fn parse(text: &str) -> Result<Self> {
        let plan: Self = toml::from_str(text)?;
        plan.check()?;
        Ok(plan)
    }

    fn check(&self) -> Result<()> {
        ensure!(
            self.format == FORMAT,
            "the plan's format is {}, and this runner reads {FORMAT}",
            self.format
        );
        check_name("run", &self.run)?;
        ensure!(
            self.budget_minutes > 0 && self.max_boots > 0,
            "budget_minutes and max_boots must be above 0"
        );
        ensure!(
            self.rtc_wake_minutes.is_none_or(|minutes| minutes > 0),
            "rtc_wake_minutes must be above 0"
        );
        ensure!(!self.steps.is_empty(), "the plan has no step");
        for (index, step) in self.steps.iter().enumerate() {
            let last = index + 1 == self.steps.len();
            step.check(last)
                .with_context(|| format!("step {:?}", step.name))?;
            ensure!(
                !self.steps[..index]
                    .iter()
                    .any(|other| other.name == step.name),
                "two steps are named {:?}",
                step.name
            );
        }
        Ok(())
    }
}

impl Step {
    /// Checks the step, which is the plan's last one if `last`.
    fn check(&self, last: bool) -> Result<()> {
        check_name("step", &self.name)?;
        ensure!(self.timeout_minutes > 0, "timeout_minutes must be above 0");
        match (self.stage, &self.variant) {
            (Stage::Hv, Some(variant)) => check_name("variant", variant)?,
            (Stage::Hv, None) => bail!("an hv step names its variant"),
            (Stage::Native, Some(_)) => bail!("a native step has no variant"),
            (Stage::Native, None) => {}
        }
        for (index, test) in self.tests.iter().enumerate() {
            check_name("test", test)?;
            ensure!(
                !self.tests[..index].contains(test),
                "the step runs {test:?} twice"
            );
            ensure!(
                test != POWEROFF || (last && index + 1 == self.tests.len()),
                "{POWEROFF} ends the run, so it can only be the last step's last test"
            );
        }
        match self.expect {
            Expect::Up => {}
            Expect::Refusal | Expect::PanicThenReplay if self.stage == Stage::Native => {
                bail!("only an hv step expects hv to refuse to start or to stop")
            }
            Expect::Refusal => ensure!(
                self.tests.is_empty(),
                "a step that expects hv to refuse to start has no OS to run tests in"
            ),
            Expect::PanicThenReplay => {}
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
