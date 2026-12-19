// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{End, Outcome, State, Status, StepResult};

/// The state of docs/bare-metal.md's example.
const EXAMPLE: &str = r#"{
  "format": 1,
  "run": "lab-a-001",
  "started": "2026-01-01T09:00:12Z",
  "boots": 3,
  "step": 1,
  "attempt": 0,
  "test": 1,
  "step_started": "2026-01-01T09:06:30Z",
  "step_boots": [1, 2],
  "status": "launched",
  "results": [{ "step": "probe", "result": "passed", "boots": [0], "reason": null }],
  "end": null
}"#;

#[test]
fn states_read_back_what_the_runner_writes() {
    let state = State::parse(EXAMPLE).unwrap();
    assert_eq!(
        (state.step, state.attempt, state.test, state.status),
        (1, 0, 1, Status::Launched)
    );
    assert_eq!(state.step_boots, [1, 2]);
    assert_eq!(
        state.results,
        [StepResult {
            step: "probe".to_owned(),
            result: Outcome::Passed,
            boots: vec![0],
            reason: None,
        }]
    );
    let mut ended = state.clone();
    ended.end = Some(End::MaxBoots);
    ended.step_started = None;
    let json = ended.to_json();
    assert!(json.contains("\"end\": \"max-boots\""), "{json}");
    assert!(json.contains("\"step_started\": null"), "{json}");
    assert_eq!(State::parse(&json).unwrap(), ended);
}

#[test]
fn states_that_the_runner_didnt_write_are_refused() {
    for (from, to, expected) in [
        ("\"format\": 1", "\"format\": 2", "format"),
        ("\"launched\"", "\"lost\"", "unknown variant"),
        ("\"end\": null", "\"end\": null, \"x\": 0", "unknown field"),
        ("lab-a-001", "Lab A", "invalid run name"),
        (
            "\"step\": \"probe\"",
            "\"step\": \"../probe\"",
            "invalid step name",
        ),
        (
            "\"step\": \"probe\"",
            "\"step\": \"con\"",
            "invalid step name",
        ),
        ("2026-01-01T09:00:12Z", "2026-01-01 09:00", "started"),
        ("2026-01-01T09:06:30Z", "yesterday", "step_started"),
    ] {
        let error = State::parse(&EXAMPLE.replace(from, to)).unwrap_err();
        let error = format!("{error:#}");
        assert!(error.contains(expected), "{expected:?}: {error}");
    }
}

#[test]
fn a_test_that_asks_to_run_again_is_counted_and_left_out_at_zero() {
    // States from before `again` read as 0, which the runner leaves out.
    let mut state = State::parse(EXAMPLE).unwrap();
    assert_eq!(state.again, 0);
    assert!(!state.to_json().contains("again"));
    state.again = 2;
    let json = state.to_json();
    assert!(json.contains("\"again\": 2"), "{json}");
    assert_eq!(State::parse(&json).unwrap(), state);
}
