// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::path::PathBuf;
use std::{env, fs, process};

use super::super::bundle::Bundle;
use super::{facts, markdown, write};

const PLAN: &str = r#"
format = 1
run = "lab-a-001"
budget_minutes = 90
max_boots = 24

[[step]]
name = "probe"
stage = "native"
tests = ["probe"]
timeout_minutes = 10

[[step]]
name = "hv-release"
stage = "hv"
variant = "release"
tests = ["root-checks"]
timeout_minutes = 15

[[step]]
name = "crash-replay"
stage = "hv"
variant = "test-crash"
expect = "panic-then-replay"
timeout_minutes = 10

[[step]]
name = "hv-debug"
stage = "hv"
variant = "debug"
timeout_minutes = 15
"#;

/// A run that stopped in its third step, after a probe that passed and a boot of hv whose root
/// found no network.
const STATE: &str = r#"{ "format": 1, "run": "lab-a-002", "boots": 3, "step": 2, "attempt": 0,
  "test": 0, "step_boots": [2], "status": "launched", "end": null, "results": [
    { "step": "probe", "result": "passed", "boots": [0], "reason": null },
    { "step": "hv-release", "result": "failed", "boots": [1],
      "reason": "root-checks: eth0 (02:00:00:aa:bb:cc) got no address" } ] }"#;

/// A bundle in a scratch directory of the test's own.
fn bundle(test: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = env::temp_dir().join(format!("hv-xtask-bare-metal-{test}-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    for (path, text) in files {
        fs::write(dir.join(path), text).unwrap();
    }
    dir
}

#[test]
fn reports_each_step_with_its_result() {
    let dir = bundle("steps", &[("plan.toml", PLAN), ("state.json", STATE)]);
    let bundle = Bundle::load(&dir).unwrap();
    let facts = facts(&bundle);
    let results: Vec<_> = (facts.steps.iter())
        .map(|step| (step.result, step.boots))
        .collect();
    let expected = [
        ("passed", &[0][..]),
        ("failed", &[1]),
        ("launched", &[2]),
        ("not run", &[]),
    ];
    assert_eq!(results, expected);
    assert_eq!(
        facts.problems,
        ["state.json: its run is lab-a-002, not lab-a-001"]
    );
    let md = markdown(&facts);
    for line in [
        "| `hv-release` | hv | `release` | up | failed | 0001 | root-checks: eth0 (<mac>) got no address |",
        "| `crash-replay` | hv | `test-crash` | panic-then-replay | launched | 0002 | - |",
        "| `hv-debug` | hv | `debug` | up | not run | - | - |",
    ] {
        assert!(md.contains(line), "{line}\n\nnot in:\n{md}");
    }
    let json = serde_json::to_value(&facts).unwrap();
    assert_eq!(json["steps"][1]["variant"], "release");
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn needs_a_plan_of_its_format_but_not_a_state() {
    let other = PLAN.replace("format = 1", "format = 2");
    let dir = bundle("plan", &[("plan.toml", &other), ("state.json", "{")]);
    let error = Bundle::load(&dir).err().unwrap();
    assert!(error.to_string().contains("format 2"), "{error:#}");
    fs::write(dir.join("plan.toml"), PLAN).unwrap();
    let bundle = Bundle::load(&dir).unwrap();
    assert!(bundle.state.is_none());
    assert!(bundle.problems[0].starts_with("state.json: "));
    fs::remove_file(dir.join("plan.toml")).unwrap();
    assert!(Bundle::load(&dir).is_err());
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn refuses_a_run_that_names_no_file_of_its_own() {
    for run in [
        "../../outside",
        "/out",
        "",
        "-a",
        "Lab",
        "nul",
        "com1",
        "lpt0",
        &"a".repeat(33),
    ] {
        let plan = PLAN.replace("lab-a-001", run);
        let dir = bundle("run", &[("plan.toml", &plan)]);
        let error = Bundle::load(&dir).err().unwrap();
        assert!(error.to_string().contains("name"), "{run}: {error:#}");
        fs::remove_dir_all(&dir).unwrap();
    }
}

#[test]
fn scrubs_every_string_that_it_writes() {
    let mac = "02-00-00-aa-bb-cc";
    let plan = PLAN
        .replace("lab-a-001", mac)
        .replace("\"debug\"", "\"02-00-00-aa-bb-dd\"");
    let dir = bundle("scrub", &[("plan.toml", &plan)]);
    let out = dir.join("report");
    write(&Bundle::load(&dir).unwrap(), &out).unwrap();
    for file in ["report.md", "facts.json"] {
        let text = fs::read_to_string(out.join(file)).unwrap();
        assert!(
            text.contains("<mac>") && !text.contains("02-00-00"),
            "{file}:\n{text}"
        );
    }
    // Each file was renamed into place, with no temporary file left behind.
    let mut files: Vec<String> = (fs::read_dir(&out).unwrap())
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .collect();
    files.sort();
    assert_eq!(files, ["facts.json", "report.md"]);
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn keeps_the_row_of_a_variant_named_like_a_label() {
    for variant in ["serialnumber", "iserial"] {
        let plan = PLAN.replace("\"debug\"", &format!("\"{variant}\""));
        let dir = bundle("label", &[("plan.toml", &plan)]);
        let out = dir.join("report");
        write(&Bundle::load(&dir).unwrap(), &out).unwrap();
        let md = fs::read_to_string(out.join("report.md")).unwrap();
        let row = format!("| `hv-debug` | hv | `{variant}` | up | not run | - | - |");
        assert!(md.contains(&row), "{row}\n\nnot in:\n{md}");
        fs::remove_dir_all(&dir).unwrap();
    }
}
