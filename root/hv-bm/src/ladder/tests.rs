// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Action, Boot, Cause, Ladder, Lost, Tested};
use crate::plan::{Plan, Stage};
use crate::state::{End, Outcome, State, Status};
use crate::time;

/// 2026-12-05T09:00:00Z.
const T0: u64 = 1_796_461_200;

/// A plan with `top`'s top-level keys and `steps`, each a step's keys `;` apart, with a timeout of
/// 10 minutes unless the step sets one.
fn plan(top: &str, steps: &[&str]) -> Plan {
    let mut text = format!("format = 1\nrun = 'r1'\n{top}\n");
    for step in steps {
        let timeout = if step.contains("timeout_minutes") {
            ""
        } else {
            "timeout_minutes = 10\n"
        };
        text += &format!("[[step]]\n{timeout}{}\n", step.replace("; ", "\n"));
    }
    Plan::parse(&text).unwrap()
}

fn native(seq: u32, now: u64) -> Boot<'static> {
    Boot {
        stage: Stage::Native,
        variant: None,
        seq,
        now,
    }
}

fn hv(variant: &'static str, seq: u32, now: u64) -> Boot<'static> {
    Boot {
        stage: Stage::Hv,
        variant: Some(variant),
        seq,
        now,
    }
}

fn run(test: &str, deadline: u64) -> Action {
    Action::Run {
        test: test.to_owned(),
        deadline,
    }
}

fn reboot(variant: Option<&str>) -> Action {
    let stage = if variant.is_some() {
        Stage::Hv
    } else {
        Stage::Native
    };
    Action::Reboot {
        stage,
        variant: variant.map(str::to_owned),
        fresh: false,
    }
}

/// The reboot into panic-then-replay's first boot of `variant`, which starts the log region over.
fn fresh(variant: &str) -> Action {
    Action::Reboot {
        stage: Stage::Hv,
        variant: Some(variant.to_owned()),
        fresh: true,
    }
}

/// Starts `plan` at `boot` from `state`, with no boot lost.
fn start<'a>(plan: &'a Plan, state: Option<State>, boot: Boot<'a>) -> (Ladder<'a>, Action) {
    Ladder::start(plan, state, boot, || panic!("no boot was lost"))
}

/// The results' outcomes and boots.
fn results(state: &State) -> Vec<(Outcome, Vec<u32>)> {
    (state.results.iter())
        .map(|result| (result.result, result.boots.clone()))
        .collect()
}

#[test]
fn a_run_climbs_its_ladder_through_native_and_hv_boots() {
    let plan = plan(
        "budget_minutes = 90\nmax_boots = 9",
        &[
            "name = 'probe'; stage = 'native'; tests = ['probe']",
            "name = 'rel'; stage = 'hv'; variant = 'release'; tests = ['checks', 'reboot']",
            "name = 'crash'; stage = 'hv'; variant = 'test-crash'; expect = 'panic-then-replay'",
        ],
    );
    // Boot 0, native: the probe runs at once.
    let (mut ladder, action) = start(&plan, None, native(0, T0));
    assert_eq!(action, run("probe", T0 + 600));
    assert_eq!(
        ladder.tested(Tested::Passed, T0 + 10),
        reboot(Some("release"))
    );
    let state = ladder.state;
    assert_eq!(
        (state.step, state.status, state.boots),
        (1, Status::Launched, 1)
    );
    // Boot 1 runs the release variant: its checks, then the reboot back into it. The step's timeout
    // counts from its launch, once boot 0's probe had passed.
    let (mut ladder, action) = start(&plan, Some(state), hv("release", 1, T0 + 60));
    assert_eq!(action, run("checks", T0 + 610));
    assert!(!ladder.rebooted);
    assert_eq!(
        ladder.tested(Tested::Passed, T0 + 90),
        reboot(Some("release"))
    );
    let (ladder, action) = start(&plan, Some(ladder.state), hv("release", 2, T0 + 120));
    assert!(ladder.rebooted);
    assert_eq!(action, fresh("test-crash"));
    // Boot 3 stops on test-crash's panic, so boot 4 is native: it boots the variant again, without
    // starting the log region over.
    let lost = || Lost {
        seq: 3,
        cause: Cause::Stopped("hv: error: test-crash".to_owned()),
    };
    let (ladder, action) = Ladder::start(&plan, Some(ladder.state), native(4, T0 + 180), lost);
    assert_eq!(action, reboot(Some("test-crash")));
    // Boot 5 replays boot 3's log and comes up: the plan is done.
    let (ladder, action) = start(&plan, Some(ladder.state), hv("test-crash", 5, T0 + 240));
    assert_eq!(action, Action::End(End::PlanDone));
    let state = ladder.state;
    assert_eq!(
        results(&state),
        [
            (Outcome::Passed, vec![0]),
            (Outcome::Passed, vec![1, 2]),
            (Outcome::Passed, vec![3, 5]),
        ]
    );
    assert_eq!((state.boots, state.end), (6, Some(End::PlanDone)));
    // An ended run only ends again.
    let (_, action) = start(&plan, Some(state), native(6, T0 + 300));
    assert_eq!(action, Action::End(End::PlanDone));
}

#[test]
fn boots_that_end_without_their_runner_decide_the_step() {
    let plan = plan(
        "budget_minutes = 90\nmax_boots = 9",
        &[
            "name = 'refuse'; stage = 'hv'; variant = 'release'; expect = 'refusal'",
            "name = 'up'; stage = 'hv'; variant = 'debug'; tests = ['a']; on_failure = 'stop'",
            "name = 'later'; stage = 'native'",
        ],
    );
    let (ladder, action) = start(&plan, None, native(0, T0));
    assert_eq!(action, reboot(Some("release")));
    // hv refused on boot 1, as the step expects.
    let refused = || Lost {
        seq: 1,
        cause: Cause::Refused("hv refuses to start: no VT-d".to_owned()),
    };
    let (ladder, action) = Ladder::start(&plan, Some(ladder.state), native(2, T0), refused);
    assert_eq!(action, reboot(Some("debug")));
    let reason = ladder.state.results[0].reason.clone();
    assert_eq!(reason.as_deref(), Some("hv refuses to start: no VT-d"));
    // The debug variant's root came up on boot 3, and the watchdog reset it during its test.
    let (ladder, action) = start(&plan, Some(ladder.state), hv("debug", 3, T0));
    assert_eq!(action, run("a", T0 + 600));
    let hung = || Lost {
        seq: 3,
        cause: Cause::Hung,
    };
    let (ladder, action) = Ladder::start(&plan, Some(ladder.state), native(4, T0), hung);
    // The step stops the run, and the step after it is skipped.
    assert_eq!(action, Action::End(End::Stopped));
    let state = ladder.state;
    assert_eq!(
        results(&state),
        [
            (Outcome::Passed, vec![1]),
            (Outcome::Hung, vec![3]),
            (Outcome::Skipped, vec![]),
        ]
    );
    let reason = state.results[1].reason.as_deref().unwrap();
    assert!(
        reason.contains("watchdog") && reason.contains("while a ran"),
        "{reason}"
    );
}

#[test]
fn failed_steps_retry_and_time_out() {
    let plan = plan(
        "budget_minutes = 90\nmax_boots = 9",
        &[
            "name = 'flaky'; stage = 'native'; tests = ['a']; retries = 1",
            "name = 'slow'; stage = 'native'; tests = ['b']",
        ],
    );
    let (mut ladder, action) = start(&plan, None, native(0, T0));
    assert_eq!(action, run("a", T0 + 600));
    // Each attempt, and each step, gets a boot of its own: the retry reboots, with its own timeout.
    assert_eq!(
        ladder.tested(Tested::Failed("a: 1".into()), T0 + 30),
        reboot(None)
    );
    assert_eq!(ladder.state.attempt, 1);
    let (mut ladder, action) = start(&plan, Some(ladder.state), native(1, T0 + 90));
    assert_eq!(action, run("a", T0 + 630));
    assert_eq!(ladder.tested(Tested::Passed, T0 + 100), reboot(None));
    let (mut ladder, action) = start(&plan, Some(ladder.state), native(2, T0 + 160));
    assert_eq!(action, run("b", T0 + 700));
    assert_eq!(
        ladder.tested(Tested::Timeout, T0 + 700),
        Action::End(End::PlanDone)
    );
    assert_eq!(
        results(&ladder.state),
        [(Outcome::Passed, vec![1]), (Outcome::Timeout, vec![2])]
    );
    // A boot that finds the step's time spent records a timeout.
    let state = State {
        end: None,
        step: 1,
        test: 0,
        status: Status::Launched,
        step_started: Some(time::format(T0)),
        ..ladder.state
    };
    let (ladder, action) = start(&plan, Some(state), native(3, T0 + 600));
    assert_eq!(action, Action::End(End::PlanDone));
    assert_eq!(ladder.state.results[1].result, Outcome::Timeout);
}

#[test]
fn the_runs_limits_end_it() {
    let steps = [
        "name = 'a'; stage = 'native'; tests = ['x']",
        "name = 'b'; stage = 'hv'; variant = 'release'; tests = ['reboot']",
    ];
    // Boot 1 of 2 can't reboot for the second time that step b needs.
    let plan = plan("budget_minutes = 90\nmax_boots = 2", &steps);
    let (mut ladder, _) = start(&plan, None, native(0, T0));
    assert_eq!(
        ladder.tested(Tested::Passed, T0 + 10),
        reboot(Some("release"))
    );
    let (ladder, action) = start(&plan, Some(ladder.state), hv("release", 1, T0));
    assert_eq!(action, Action::End(End::MaxBoots));
    assert_eq!(
        results(&ladder.state),
        [(Outcome::Passed, vec![0]), (Outcome::Failed, vec![1])]
    );
    // A boot past the cap, here the default boot after hv refused as expected, starts nothing.
    let refusing = [
        "name = 'r'; stage = 'hv'; variant = 'release'; expect = 'refusal'",
        steps[0],
    ];
    // `plan` is this test's plan here, so the helper takes its path.
    let plan_2 = self::plan("budget_minutes = 90\nmax_boots = 2", &refusing);
    let (ladder, _) = start(&plan_2, None, native(0, T0));
    let refused = || Lost {
        seq: 1,
        cause: Cause::Refused("hv refuses to start: no VT-d".to_owned()),
    };
    let (ladder, action) = Ladder::start(&plan_2, Some(ladder.state), native(2, T0), refused);
    assert_eq!(action, Action::End(End::MaxBoots));
    assert_eq!(
        results(&ladder.state),
        [(Outcome::Passed, vec![1]), (Outcome::Skipped, vec![])]
    );
    // Once the budget is spent, no step starts.
    let plan = plan_budget(&steps);
    let (mut ladder, _) = start(&plan, None, native(0, T0));
    assert_eq!(
        ladder.tested(Tested::Passed, T0 + 60),
        Action::End(End::Budget)
    );
    assert_eq!(
        results(&ladder.state),
        [(Outcome::Passed, vec![0]), (Outcome::Skipped, vec![])]
    );
}

/// A plan of `steps` with a one-minute budget.
fn plan_budget(steps: &[&str]) -> Plan {
    plan("budget_minutes = 1\nmax_boots = 9", steps)
}

#[test]
fn a_new_run_starts_over() {
    let plan_1 = plan(
        "budget_minutes = 9\nmax_boots = 9",
        &["name = 'a'; stage = 'native'"],
    );
    let (ladder, action) = start(&plan_1, None, native(0, T0));
    assert_eq!(action, Action::End(End::PlanDone));
    let mut plan_2 = plan(
        "budget_minutes = 9\nmax_boots = 9",
        &["name = 'a'; stage = 'native'; tests = ['x']"],
    );
    plan_2.run = "r2".to_owned();
    let (ladder, action) = start(&plan_2, Some(ladder.state), native(0, T0 + 60));
    // The run's 9 minutes end before the step's 10.
    assert_eq!(action, run("x", T0 + 600));
    let state = ladder.state;
    assert_eq!((state.run.as_str(), state.end), ("r2", None));
    assert!(state.results.is_empty());
    assert_eq!(state.started, time::format(T0 + 60));
}

#[test]
fn time_and_boots_are_checked_wherever_the_run_goes_on() {
    // The run's budget caps a test's deadline, and ends the run within a step.
    let plan_1 = plan(
        "budget_minutes = 10\nmax_boots = 9",
        &[
            "name = 'h'; stage = 'hv'; variant = 'release'; tests = ['x', 'y']; timeout_minutes = 30",
        ],
    );
    let (ladder, _) = start(&plan_1, None, native(0, T0));
    let (mut ladder, action) = start(&plan_1, Some(ladder.state), hv("release", 1, T0 + 60));
    assert_eq!(action, run("x", T0 + 600));
    assert_eq!(
        ladder.tested(Tested::Passed, T0 + 600),
        Action::End(End::Budget)
    );
    assert_eq!(results(&ladder.state), [(Outcome::Failed, vec![1])]);
    // panic-then-replay's second boot is due only within the step's timeout.
    let plan_2 = plan(
        "budget_minutes = 90\nmax_boots = 9",
        &[
            "name = 'c'; stage = 'hv'; variant = 'test-crash'; expect = 'panic-then-replay'; timeout_minutes = 5",
        ],
    );
    let (ladder, _) = start(&plan_2, None, native(0, T0));
    let stopped = || Lost {
        seq: 1,
        cause: Cause::Stopped("hv: fatal: test-crash".to_owned()),
    };
    let (ladder, action) = Ladder::start(&plan_2, Some(ladder.state), native(2, T0 + 400), stopped);
    assert_eq!(action, Action::End(End::PlanDone));
    assert_eq!(results(&ladder.state), [(Outcome::Timeout, vec![1])]);
    // A later boot in the launched stage means that the launched boot ended without its runner.
    let plan_3 = plan(
        "budget_minutes = 90\nmax_boots = 9",
        &["name = 'n'; stage = 'native'; tests = ['reboot', 'x']"],
    );
    let (ladder, action) = start(&plan_3, None, native(0, T0));
    assert_eq!(action, reboot(None));
    let hung = || Lost {
        seq: 1,
        cause: Cause::Hung,
    };
    let (ladder, action) = Ladder::start(&plan_3, Some(ladder.state), native(2, T0 + 120), hung);
    assert_eq!(action, Action::End(End::PlanDone));
    assert!(!ladder.rebooted);
    assert_eq!(results(&ladder.state), [(Outcome::Hung, vec![0, 1])]);
    // A retry that the run's end cuts short replaces its first attempt's result.
    let plan_4 = plan(
        "budget_minutes = 90\nmax_boots = 3",
        &["name = 'r'; stage = 'hv'; variant = 'release'; tests = ['a', 'reboot']; retries = 1"],
    );
    let (ladder, _) = start(&plan_4, None, native(0, T0));
    let (mut ladder, _) = start(&plan_4, Some(ladder.state), hv("release", 1, T0 + 60));
    let failed = ladder.tested(Tested::Failed("a: 1".into()), T0 + 70);
    assert_eq!(failed, reboot(Some("release")));
    let (mut ladder, _) = start(&plan_4, Some(ladder.state), hv("release", 2, T0 + 120));
    assert_eq!(
        ladder.tested(Tested::Passed, T0 + 130),
        Action::End(End::MaxBoots)
    );
    assert_eq!(results(&ladder.state), [(Outcome::Failed, vec![2])]);
    // A state that the plan can't hold ends the run.
    let mut state = State::new(&plan_3.run, T0);
    (state.step, state.status) = (1, Status::Up);
    let (_, action) = start(&plan_3, Some(state.clone()), native(1, T0));
    assert_eq!(action, Action::End(End::BadState));
    (state.step, state.test) = (0, 3);
    let (_, action) = start(&plan_3, Some(state), native(1, T0));
    assert_eq!(action, Action::End(End::BadState));
}

#[test]
fn late_boots_and_step_timeouts_keep_their_causes() {
    // A boot that comes up after its step's time finds no test to pass it with.
    let plan_1 = plan(
        "budget_minutes = 90\nmax_boots = 9",
        &["name = 't'; stage = 'hv'; variant = 'release'; timeout_minutes = 5"],
    );
    let (ladder, _) = start(&plan_1, None, native(0, T0));
    let (ladder, action) = start(&plan_1, Some(ladder.state), hv("release", 1, T0 + 400));
    assert_eq!(action, Action::End(End::PlanDone));
    assert_eq!(results(&ladder.state), [(Outcome::Timeout, vec![1])]);
    // A test that the step's deadline stopped times out the step, even when stopping it took the
    // run past its own deadline, which then ends the run before the retry.
    let plan_2 = plan(
        "budget_minutes = 10\nmax_boots = 9",
        &[
            "name = 'a'; stage = 'native'; tests = ['p']",
            "name = 's'; stage = 'native'; tests = ['x']; timeout_minutes = 9; retries = 1",
        ],
    );
    let (mut ladder, _) = start(&plan_2, None, native(0, T0));
    assert_eq!(ladder.tested(Tested::Passed, T0 + 55), reboot(None));
    let (mut ladder, action) = start(&plan_2, Some(ladder.state), native(1, T0 + 60));
    assert_eq!(action, run("x", T0 + 595));
    assert_eq!(
        ladder.tested(Tested::Timeout, T0 + 605),
        Action::End(End::Budget)
    );
    assert_eq!(
        results(&ladder.state),
        [(Outcome::Passed, vec![0]), (Outcome::Timeout, vec![1])]
    );
}

#[test]
fn poweroff_passes_the_last_step_and_ends_the_run() {
    let plan = plan(
        "budget_minutes = 60\nmax_boots = 4",
        &["name = 's1'; stage = 'native'; tests = ['x', 'poweroff']"],
    );
    let (mut ladder, action) = start(&plan, None, native(0, T0));
    assert_eq!(action, run("x", T0 + 600));
    assert!(!ladder.powered_off);
    assert_eq!(
        ladder.tested(Tested::Passed, T0 + 60),
        Action::End(End::PlanDone)
    );
    assert!(ladder.powered_off);
    assert_eq!(ladder.state.results[0].result, Outcome::Passed);
}

/// The reboot at once for a test that asked to run again in `variant`.
fn again(variant: &str) -> Action {
    Action::Again {
        stage: Stage::Hv,
        variant: Some(variant.to_owned()),
    }
}

#[test]
fn a_test_that_asks_runs_again_after_a_reboot_as_things_stand() {
    let plan = plan(
        "budget_minutes = 90\nmax_boots = 9",
        &["name = 's'; stage = 'hv'; variant = 'release'; tests = ['reboot', 'x', 'y']"],
    );
    let (ladder, action) = start(&plan, None, native(0, T0));
    assert_eq!(action, reboot(Some("release")));
    let (ladder, action) = start(&plan, Some(ladder.state), hv("release", 1, T0 + 60));
    assert_eq!(action, reboot(Some("release")));
    let (mut ladder, action) = start(&plan, Some(ladder.state), hv("release", 2, T0 + 120));
    assert!(ladder.rebooted);
    assert_eq!(action, run("x", T0 + 600));
    // x asks twice: each time, the step's next boot runs it again, and the boot that it comes back
    // from isn't `reboot`'s.
    assert_eq!(ladder.tested(Tested::Again, T0 + 150), again("release"));
    assert_eq!(
        (ladder.state.test, ladder.state.again, ladder.state.status),
        (1, 1, Status::Launched)
    );
    let (mut ladder, action) = start(&plan, Some(ladder.state), hv("release", 3, T0 + 200));
    assert!(!ladder.rebooted);
    assert_eq!((action, ladder.state.again), (run("x", T0 + 600), 1));
    assert_eq!(ladder.tested(Tested::Again, T0 + 230), again("release"));
    let (mut ladder, action) = start(&plan, Some(ladder.state), hv("release", 4, T0 + 280));
    assert_eq!((action, ladder.state.again), (run("x", T0 + 600), 2));
    // Then it passes, and the step goes on with y in the same boot.
    assert_eq!(ladder.tested(Tested::Passed, T0 + 300), run("y", T0 + 600));
    assert_eq!(ladder.state.again, 0);
    assert_eq!(
        ladder.tested(Tested::Passed, T0 + 320),
        Action::End(End::PlanDone)
    );
    assert_eq!(
        results(&ladder.state),
        [(Outcome::Passed, vec![1, 2, 3, 4])]
    );
}

#[test]
fn a_test_that_keeps_asking_runs_out_of_boots_or_time() {
    // Each boot for a test that asks counts against the run's boots...
    let plan_1 = plan(
        "budget_minutes = 90\nmax_boots = 3",
        &["name = 's'; stage = 'hv'; variant = 'release'; tests = ['x']"],
    );
    let (ladder, _) = start(&plan_1, None, native(0, T0));
    let (mut ladder, _) = start(&plan_1, Some(ladder.state), hv("release", 1, T0 + 60));
    assert_eq!(ladder.tested(Tested::Again, T0 + 90), again("release"));
    let (mut ladder, _) = start(&plan_1, Some(ladder.state), hv("release", 2, T0 + 150));
    assert_eq!(
        ladder.tested(Tested::Again, T0 + 180),
        Action::End(End::MaxBoots)
    );
    assert_eq!(ladder.state.again, 0);
    assert_eq!(results(&ladder.state), [(Outcome::Failed, vec![1, 2])]);
    // ...and against the step's time, which ends the attempt as a timeout.
    let (ladder, _) = start(&plan_1, None, native(0, T0));
    let (mut ladder, _) = start(&plan_1, Some(ladder.state), hv("release", 1, T0 + 60));
    assert_eq!(
        ladder.tested(Tested::Again, T0 + 600),
        Action::End(End::PlanDone)
    );
    assert_eq!(ladder.state.again, 0);
    assert_eq!(results(&ladder.state), [(Outcome::Timeout, vec![1])]);
}
