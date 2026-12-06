// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The runner's decisions (docs/bare-metal.md, "Unattended runs"): from the plan, the run's state,
//! and what this boot is, where the run goes next. They're pure: the runner carries out each
//! [`Action`], and writes the state before every reboot and at the end.

use crate::plan::{Expect, OnFailure, POWEROFF, Plan, Stage, Step};
use crate::state::{End, Outcome, State, Status, StepResult};
use crate::time;

/// The test that reboots into the step's stage and variant again, and goes on with the next test.
pub const REBOOT: &str = "reboot";

/// What this boot is, from the kernel's command line and the clock.
pub struct Boot<'a> {
    pub stage: Stage,
    /// hv's variant, on a boot of hv.
    pub variant: Option<&'a str>,
    /// The number of this boot's directory, from 0 at the run's first boot.
    pub seq: u32,
    /// Now, in seconds since the Unix epoch.
    pub now: u64,
}

/// A boot of the current step that ended without its runner: before its OS came up, or while it
/// ran the step's tests.
pub struct Lost {
    /// The number of its directory.
    pub seq: u32,
    pub cause: Cause,
}

/// What ended a lost boot, from the evidence that this boot found: hvloader's copy of hv's log,
/// and the platform watchdog's record.
#[derive(Debug, PartialEq, Eq)]
pub enum Cause {
    /// hv refused to start: its line.
    Refused(String),
    /// hv stopped on a fatal error: its line.
    Stopped(String),
    /// The platform's watchdog reset the machine.
    Hung,
    Unknown,
}

/// What the runner does next.
#[derive(Debug, PartialEq, Eq)]
pub enum Action {
    /// Run the current step's next test, and stop it at `deadline`, in seconds since the Unix
    /// epoch.
    Run { test: String, deadline: u64 },
    /// Write the one-shot for this stage and variant, and reboot. With `fresh`, hvloader clears
    /// the persistent log region before it starts hv: panic-then-replay's first boot starts the
    /// region over, whatever earlier boots left in it.
    Reboot {
        stage: Stage,
        variant: Option<String>,
        fresh: bool,
    },
    /// Write the one-shot for this stage and variant, and reboot at once, as things stand, for the
    /// test that asked to run again: nothing stops first, so that the reset ends what the test left
    /// running. The next boot runs the test again.
    Again {
        stage: Stage,
        variant: Option<String>,
    },
    /// Pack the run's bundle, upload it if the plan says so, and power off.
    End(End),
}

/// How a test ended.
pub enum Tested {
    Passed,
    Failed(String),
    /// It ran past its deadline, the step's or the run's.
    Timeout,
    /// It asked to run again after a reboot, as things stand, before its deadline.
    Again,
}

/// An unattended run, at this boot.
pub struct Ladder<'a> {
    plan: &'a Plan,
    boot: Boot<'a>,
    pub state: State,
    /// Whether this boot came back from the step's `reboot`, which then passed.
    pub rebooted: bool,
    /// Whether the step's `poweroff` passed in this boot, which then ends the run.
    pub powered_off: bool,
    /// The step's index and its attempt that this boot hosts, if any: each attempt starts on a boot
    /// of its own, so that a boot's evidence belongs to one attempt, and a retry gets a clean machine.
    pub hosted: Option<(usize, u32)>,
}

impl<'a> Ladder<'a> {
    /// Takes the run up at this boot: from `state`, unless there's none or it's another run's.
    /// `lost` says how the current step's last boot ended, if it ended without its runner.
    pub fn start(
        plan: &'a Plan,
        state: Option<State>,
        boot: Boot<'a>,
        lost: impl FnOnce() -> Lost,
    ) -> (Self, Action) {
        let fresh = (state.as_ref()).is_none_or(|state| state.run != plan.run);
        let state = (state.filter(|_| !fresh)).unwrap_or_else(|| State::new(&plan.run, boot.now));
        // A boot that a launch made is the one after the boots that the state counts.
        let launched = state.boots;
        let mut ladder = Self {
            plan,
            boot,
            state,
            rebooted: false,
            powered_off: false,
            hosted: None,
        };
        ladder.state.boots = ladder.boot.seq + 1;
        let action = match ladder.state.end {
            Some(end) => Action::End(end),
            None if fresh => ladder.begin(),
            None if !ladder.consistent() => ladder.end(End::BadState),
            None => ladder.resume(launched, lost),
        };
        (ladder, action)
    }

    /// Whether the state's place exists in the plan: a step of it, at most past its last test, with
    /// results for at most the steps up to it. A plan changed under a run's name may not hold it.
    fn consistent(&self) -> bool {
        let state = &self.state;
        (self.plan.steps.get(state.step)).is_some_and(|step| state.test <= step.tests.len())
            && state.results.len() <= state.step + 1
    }

    /// Goes on after the current step's test that the last [`Action::Run`] named, which ended at
    /// `now`, in seconds since the Unix epoch.
    pub fn tested(&mut self, tested: Tested, now: u64) -> Action {
        self.boot.now = now;
        match tested {
            Tested::Passed => {
                self.state.test += 1;
                self.state.again = 0;
                self.proceed()
            }
            Tested::Failed(reason) => self.finish(Outcome::Failed, Some(reason)),
            // The run's deadline, when it came before the step's, cut the test short. A step's
            // timeout goes through `finish`, which checks the run's budget before a retry or the
            // next step.
            Tested::Timeout if self.run_deadline() < self.deadline() => self.end(End::Budget),
            Tested::Timeout => {
                let test = &self.step().tests[self.state.test];
                let reason = format!("{test} ran past the step's timeout");
                self.finish(Outcome::Timeout, Some(reason))
            }
            // The test stays the current one, for the next boot of the step's stage and variant,
            // which the run's boots and the step's time bound as they bound any of the step's boots.
            Tested::Again => {
                if let Some(action) = self.bounded() {
                    return action;
                }
                self.state.again += 1;
                self.state.status = Status::Launched;
                let step = self.step();
                Action::Again {
                    stage: step.stage,
                    variant: step.variant.clone(),
                }
            }
        }
    }

    fn step(&self) -> &'a Step {
        &self.plan.steps[self.state.step]
    }

    /// Takes the current step up again in this boot. `launched` is the number of the boot that the
    /// step's last launch made: a later boot in the step's stage and variant, such as the native
    /// default after a native boot that hung, means that the launched boot ended without its runner.
    fn resume(&mut self, launched: u32, lost: impl FnOnce() -> Lost) -> Action {
        let step = self.step();
        let ours = self.boot.stage == step.stage
            && self.boot.variant == step.variant.as_deref()
            && self.boot.seq == launched;
        match self.state.status {
            Status::Launched if ours => {
                self.hosted = Some((self.state.step, self.state.attempt));
                self.state.step_boots.push(self.boot.seq);
                self.state.status = Status::Up;
                let last = self.state.test.checked_sub(1).map(|test| &step.tests[test]);
                // A boot for a test that asked to run again comes back from that test, not the one
                // before it.
                self.rebooted = self.state.again == 0 && last.is_some_and(|test| test == REBOOT);
                match step.expect {
                    Expect::Refusal => {
                        let reason = "hv started, and the step expects it to refuse";
                        self.finish(Outcome::Failed, Some(reason.to_owned()))
                    }
                    Expect::PanicThenReplay if self.state.step_boots.len() == 1 => {
                        let reason =
                            "the variant's first boot came up, and the step expects it to stop";
                        self.finish(Outcome::Failed, Some(reason.to_owned()))
                    }
                    // A boot that comes up late, as a replay boot or after a `reboot`, may find the
                    // step's or the run's time spent.
                    _ => match self.out_of_time() {
                        Some(action) => action,
                        None => self.proceed(),
                    },
                }
            }
            Status::Launched => {
                let lost = lost();
                // A launch that hvloader couldn't boot, which booted the default in the same boot
                // instead, makes this boot the attempt's.
                if lost.seq == self.boot.seq {
                    self.hosted = Some((self.state.step, self.state.attempt));
                }
                self.state.step_boots.push(lost.seq);
                let first = self.state.step_boots.len() == 1;
                match (step.expect, lost.cause) {
                    (Expect::Refusal, Cause::Refused(line)) => {
                        self.finish(Outcome::Passed, Some(line))
                    }
                    (Expect::PanicThenReplay, Cause::Stopped(_)) if first => self.launch(),
                    (_, cause) => self.lose(cause, "before its OS came up"),
                }
            }
            Status::Up => {
                let during = match step.tests.get(self.state.test) {
                    Some(test) => format!("while {test} ran"),
                    None => "after its tests".to_owned(),
                };
                self.lose(lost().cause, &during)
            }
            Status::Done | Status::Failed | Status::Timeout | Status::Hung => self.advance(),
        }
    }

    /// Ends the current attempt after one of its boots ended without its runner, `when`.
    fn lose(&mut self, cause: Cause, when: &str) -> Action {
        let (outcome, reason) = match cause {
            Cause::Refused(line) | Cause::Stopped(line) => (Outcome::Failed, line),
            Cause::Hung => (
                Outcome::Hung,
                format!("the platform's watchdog reset the machine {when}"),
            ),
            Cause::Unknown => (Outcome::Failed, format!("the step's boot ended {when}")),
        };
        self.finish(outcome, Some(reason))
    }

    /// Runs the current step's next test, if it has one and there's time left for it, or passes the
    /// step.
    fn proceed(&mut self) -> Action {
        let Some(test) = self.step().tests.get(self.state.test) else {
            return self.finish(Outcome::Passed, None);
        };
        if let Some(action) = self.out_of_time() {
            return action;
        }
        let deadline = self.deadline().min(self.run_deadline());
        match test.as_str() {
            REBOOT => {
                self.state.test += 1;
                self.launch()
            }
            // The last test of the run: the runner powers the machine off at the run's end.
            POWEROFF => {
                self.state.test += 1;
                self.powered_off = true;
                self.finish(Outcome::Passed, None)
            }
            test => Action::Run {
                test: test.to_owned(),
                deadline,
            },
        }
    }

    /// Ends the current attempt, and records it: a retry's result replaces its earlier attempt's.
    /// Then retries the step if it failed and has retries left, or goes on.
    fn finish(&mut self, outcome: Outcome, reason: Option<String>) -> Action {
        let step = self.step();
        self.state.again = 0;
        self.state.status = match outcome {
            Outcome::Passed | Outcome::Skipped => Status::Done,
            Outcome::Failed => Status::Failed,
            Outcome::Timeout => Status::Timeout,
            Outcome::Hung => Status::Hung,
        };
        self.state.results.truncate(self.state.step);
        self.state.results.push(StepResult {
            step: step.name.clone(),
            result: outcome,
            boots: self.state.step_boots.clone(),
            reason,
        });
        if outcome == Outcome::Passed {
            self.advance()
        } else if self.state.attempt < step.retries {
            self.state.attempt += 1;
            self.begin()
        } else if step.on_failure == OnFailure::Stop {
            self.end(End::Stopped)
        } else {
            self.advance()
        }
    }

    /// Moves on to the next step.
    fn advance(&mut self) -> Action {
        self.state.step += 1;
        self.state.attempt = 0;
        self.state.step_boots.clear();
        self.state.step_started = None;
        if self.state.step == self.plan.steps.len() {
            return self.end(End::PlanDone);
        }
        self.begin()
    }

    /// Starts the current step's attempt, in this boot if it can run here and hosts no attempt yet,
    /// or with a reboot, unless the run's budget is spent.
    fn begin(&mut self) -> Action {
        if self.boot.now >= self.run_deadline() {
            return self.end(End::Budget);
        }
        // A boot past the plan's cap, such as the default boot after a boot of hv that refused,
        // starts nothing: hvloader's own cap may be higher.
        if self.state.boots > self.plan.max_boots {
            return self.end(End::MaxBoots);
        }
        self.state.test = 0;
        self.state.step_boots.clear();
        self.state.step_started = Some(time::format(self.boot.now));
        if self.step().stage == Stage::Native
            && self.boot.stage == Stage::Native
            && self.hosted.is_none()
        {
            self.hosted = Some((self.state.step, self.state.attempt));
            self.state.step_boots.push(self.boot.seq);
            self.state.status = Status::Up;
            return self.proceed();
        }
        self.launch()
    }

    /// Reboots into the current step's stage and variant, unless the run's or the step's time is
    /// spent, or that's a boot too many.
    fn launch(&mut self) -> Action {
        if let Some(action) = self.bounded() {
            return action;
        }
        self.state.status = Status::Launched;
        let step = self.step();
        Action::Reboot {
            stage: step.stage,
            variant: step.variant.clone(),
            fresh: step.expect == Expect::PanicThenReplay && self.state.step_boots.is_empty(),
        }
    }

    /// Ends the run, or the current attempt, if another of its boots can't start: the run's or the
    /// step's time is spent, or that's a boot too many.
    fn bounded(&mut self) -> Option<Action> {
        if let Some(action) = self.out_of_time() {
            return Some(action);
        }
        if self.state.boots >= self.plan.max_boots {
            return Some(self.end(End::MaxBoots));
        }
        None
    }

    /// When the current attempt's time runs out: its first boot's start plus the step's timeout.
    fn deadline(&self) -> u64 {
        let started = (self.state.step_started.as_deref()).and_then(time::parse);
        started.unwrap_or(self.boot.now) + u64::from(self.step().timeout_minutes) * 60
    }

    /// When the run's budget runs out.
    fn run_deadline(&self) -> u64 {
        let started = time::parse(&self.state.started).unwrap_or(self.boot.now);
        started + u64::from(self.plan.budget_minutes) * 60
    }

    /// Ends the run if its budget is spent, or the current attempt if the step's timeout is.
    fn out_of_time(&mut self) -> Option<Action> {
        if self.boot.now >= self.run_deadline() {
            Some(self.end(End::Budget))
        } else if self.boot.now >= self.deadline() {
            let reason = "the step's timeout ran out".to_owned();
            Some(self.finish(Outcome::Timeout, Some(reason)))
        } else {
            None
        }
    }

    /// Ends the run. A step that the end cut short fails, and those after it are skipped.
    fn end(&mut self, end: End) -> Action {
        self.state.again = 0;
        // A cut attempt's result replaces its step's earlier attempt's.
        if matches!(self.state.status, Status::Launched | Status::Up) {
            self.state.results.truncate(self.state.step);
        }
        for index in self.state.results.len()..self.plan.steps.len() {
            let cut = index == self.state.step && !self.state.step_boots.is_empty();
            let reason = match end {
                End::Budget => "the run's budget ran out during the step",
                End::MaxBoots => "the run's boots ran out during the step",
                _ => "the run ended during the step",
            };
            self.state.results.push(StepResult {
                step: self.plan.steps[index].name.clone(),
                result: if cut {
                    Outcome::Failed
                } else {
                    Outcome::Skipped
                },
                boots: if cut {
                    self.state.step_boots.clone()
                } else {
                    Vec::new()
                },
                reason: cut.then(|| reason.to_owned()),
            });
        }
        self.state.end = Some(end);
        Action::End(end)
    }
}

#[cfg(test)]
mod tests;
