use std::{env, fs, process};

use hv_bm::state::{End, Outcome, State, StepResult};

use super::{check_state, check_sum};
use crate::qemu::scenario::Ladder;

/// A run that ended `end`, whose steps `probe` and `hv` ended `probe` and `hv`.
fn state(end: Option<End>, probe: Outcome, hv: Outcome) -> State {
    let mut state = State::new("rehearsal", 0);
    state.end = end;
    let result = |step: &str, result, reason: Option<&str>| StepResult {
        step: step.to_owned(),
        result,
        boots: vec![0],
        reason: reason.map(str::to_owned),
    };
    state.results = vec![
        result("probe", probe, None),
        result("hv", hv, Some("hv refuses to start: the host bridge")),
    ];
    state
}

#[test]
fn a_ladders_run_ends_as_the_scenario_says() {
    let expected = Ladder {
        end: End::PlanDone,
        steps: [("probe", Outcome::Passed), ("hv", Outcome::Failed)]
            .map(|(step, outcome)| (step.to_owned(), outcome))
            .into(),
    };
    let done = Some(End::PlanDone);
    check_state(&state(done, Outcome::Passed, Outcome::Failed), &expected).unwrap();
    let error = |state| check_state(&state, &expected).unwrap_err().to_string();
    let running = error(state(None, Outcome::Passed, Outcome::Failed));
    assert!(
        running.contains("ended not yet, not plan-done"),
        "{running}"
    );
    let budget = error(state(Some(End::Budget), Outcome::Passed, Outcome::Failed));
    assert!(budget.contains("ended budget"), "{budget}");
    // A step's result says why it ended so.
    let passed = error(state(done, Outcome::Passed, Outcome::Passed));
    assert!(passed.contains("hv ended passed, not failed"), "{passed}");
    let hung = error(state(done, Outcome::Hung, Outcome::Failed));
    assert!(hung.contains("probe ended hung, not passed"), "{hung}");
    let mut missing = state(done, Outcome::Passed, Outcome::Failed);
    missing.results.pop();
    let missing = error(missing);
    assert!(missing.contains("no result for the step hv"), "{missing}");
}

#[test]
fn the_bundle_must_match_its_sum() {
    let dir = env::temp_dir().join(format!("hv-xtask-ladder-sum-{}", process::id()));
    fs::create_dir_all(&dir).unwrap();
    let (bundle, sum) = (dir.join("rehearsal.tar.gz"), dir.join("rehearsal.sha256"));
    fs::write(&bundle, "abc").unwrap();
    // `sha256sum`'s line for FIPS 180-2's first example.
    let abc = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    fs::write(&sum, format!("{abc}  rehearsal.tar.gz\n")).unwrap();
    check_sum(&bundle, &sum).unwrap();
    fs::write(&bundle, "abd").unwrap();
    assert!(check_sum(&bundle, &sum).is_err());
    fs::remove_dir_all(&dir).unwrap();
}
