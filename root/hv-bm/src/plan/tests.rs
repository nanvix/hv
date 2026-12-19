// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Expect, OnFailure, POWEROFF, Plan, Stage, Upload};

/// The plan of docs/bare-metal.md's example.
const EXAMPLE: &str = r#"
format = 1
run = "lab-a-001"
budget_minutes = 90
max_boots = 24
upload = "none"

[[step]]
name = "probe"
stage = "native"
tests = ["probe"]
timeout_minutes = 10

[[step]]
name = "hv-release"
stage = "hv"
variant = "release"
tests = ["root-checks", "reboot"]
timeout_minutes = 15

[[step]]
name = "crash-replay"
stage = "hv"
variant = "test-crash"
expect = "panic-then-replay"
timeout_minutes = 10
"#;

#[test]
fn the_example_plan_parses_with_its_defaults() {
    let plan = Plan::parse(EXAMPLE).unwrap();
    assert_eq!((plan.run.as_str(), plan.budget_minutes), ("lab-a-001", 90));
    assert_eq!((plan.max_boots, plan.upload), (24, Upload::None));
    let [probe, release, crash] = &plan.steps[..] else {
        panic!("{} steps", plan.steps.len());
    };
    assert_eq!((probe.stage, &probe.variant), (Stage::Native, &None));
    assert_eq!(probe.tests, ["probe"]);
    assert_eq!(release.variant.as_deref(), Some("release"));
    assert_eq!(release.tests, ["root-checks", "reboot"]);
    let defaults = (release.on_failure, release.retries, release.expect);
    assert_eq!(defaults, (OnFailure::Continue, 0, Expect::Up));
    assert_eq!(crash.expect, Expect::PanicThenReplay);
    assert!(crash.tests.is_empty());
    assert_eq!((plan.wake_on_lan, plan.rtc_wake_minutes), (false, None));
    let wakes = self::plan(
        "wake_on_lan = true; rtc_wake_minutes = 60",
        &["name = 's'; stage = 'native'"],
    );
    let wakes = Plan::parse(&wakes).unwrap();
    assert_eq!(
        (wakes.wake_on_lan, wakes.rtc_wake_minutes),
        (true, Some(60))
    );
}

/// A plan of `steps`, each a step's keys `;` apart, with `top`'s top-level keys, `;` apart, in place
/// of the defaults of the same names.
fn plan(top: &str, steps: &[&str]) -> String {
    let mut keys = vec![
        ("format", "1"),
        ("run", "'r'"),
        ("budget_minutes", "9"),
        ("max_boots", "9"),
    ];
    for pair in top.split("; ").filter(|pair| !pair.is_empty()) {
        let (key, value) = pair.split_once(" = ").unwrap();
        keys.retain(|&(name, _)| name != key);
        keys.push((key, value));
    }
    let mut text: String = keys
        .iter()
        .map(|(key, value)| format!("{key} = {value}\n"))
        .collect();
    for step in steps {
        text += &format!(
            "[[step]]\ntimeout_minutes = 5\n{}\n",
            step.replace("; ", "\n")
        );
    }
    text
}

#[test]
fn plans_that_the_runner_cant_follow_are_refused() {
    let native = "name = 's'; stage = 'native'";
    let hv = "name = 's'; stage = 'hv'; variant = 'r'";
    let poweroff_last = format!("{native}; tests = ['x', '{POWEROFF}']");
    for (top, steps, expected) in [
        ("format = 2", vec![native], "format"),
        ("run = 'a b'", vec![native], "invalid run name"),
        ("max_boots = 0", vec![native], "above 0"),
        ("rtc_wake_minutes = 0", vec![native], "above 0"),
        ("upload = 'ftp'", vec![native], "unknown variant"),
        ("color = 1", vec![native], "unknown field"),
        ("step = []", vec![], "no step"),
        ("", vec!["name = 's'; stage = 'cold'"], "unknown variant"),
        (
            "",
            vec!["name = 'S'; stage = 'native'"],
            "invalid step name",
        ),
        ("", vec!["name = 'nul'; stage = 'native'"], "device name"),
        ("", vec![native, native], "two steps"),
        ("", vec!["name = 's'; stage = 'hv'"], "names its variant"),
        (
            "",
            vec!["name = 's'; stage = 'hv'; variant = 'com1'"],
            "device name",
        ),
        ("", vec![&format!("{native}; variant = 'r'")], "no variant"),
        ("", vec![&format!("{hv}; tests = ['a', 'a']")], "twice"),
        (
            "",
            vec![&format!("{hv}; tests = ['{POWEROFF}', 'x']")],
            "last",
        ),
        (
            "",
            vec![&poweroff_last, "name = 't'; stage = 'native'"],
            "last",
        ),
        (
            "",
            vec![&format!("{native}; expect = 'refusal'")],
            "only an hv step",
        ),
        (
            "",
            vec![&format!("{hv}; expect = 'refusal'; tests = ['x']")],
            "no OS",
        ),
    ] {
        let error = format!("{:#}", Plan::parse(&plan(top, &steps)).unwrap_err());
        assert!(error.contains(expected), "{expected:?}: {error}");
    }
    assert!(Plan::parse(&plan("", &[&poweroff_last])).is_ok());
    let error = Plan::parse(&plan("", &[native]).replace("= 5", "= 0")).unwrap_err();
    assert!(
        format!("{error:#}").contains("timeout_minutes"),
        "{error:#}"
    );
}
