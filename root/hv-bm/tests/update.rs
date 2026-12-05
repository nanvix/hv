// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The self-update's check of a new run, on a stick of the test's own, in a scratch directory of
//! Cargo's target directory.

use std::fs;
use std::path::PathBuf;

use hv_bm::plan::Plan;
use hv_bm::state::State;
use hv_bm::update::new_run;

/// An empty stick of the test's own: its HVRESULTS, and its ESP, with the variant `release`.
fn volumes(test: &str) -> (PathBuf, PathBuf) {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("hv-bm-update")
        .join(test);
    fs::remove_dir_all(&dir).ok();
    let (results, esp) = (dir.join("results"), dir.join("esp"));
    fs::create_dir_all(&results).unwrap();
    fs::create_dir_all(esp.join("EFI/hv/v/release")).unwrap();
    (results, esp)
}

#[test]
fn only_a_run_new_to_the_stick_is_an_update() {
    let (results, _) = volumes("new-run");
    let plan = r#"format = 1
run = "lab-a-001"
budget_minutes = 60
max_boots = 8

[[step]]
name = "probe"
stage = "native"
timeout_minutes = 10
"#;
    let plan = Plan::parse(plan).unwrap();
    let state = State::new("lab-a-000", 0);
    let new = |run| new_run(run, &plan, Some(&state), &results).unwrap();
    assert!(!new("lab-a-001"));
    assert!(!new("lab-a-000"));
    assert!(new("lab-a-002"));
    // Archived runs aren't new either, even while their archive is partial.
    fs::create_dir_all(results.join("runs/lab-a-002/boot")).unwrap();
    fs::create_dir_all(results.join("runs/lab-a-003.partial/boot")).unwrap();
    assert!(!new("lab-a-002"));
    assert!(!new("lab-a-003"));
    assert!(new("lab-a-004"));
    // FAT compares names without regard to case, and so does the check.
    fs::create_dir_all(results.join("runs/LAB-A-005/boot")).unwrap();
    fs::create_dir_all(results.join("runs/Lab-A-006.PARTIAL/boot")).unwrap();
    assert!(!new("lab-a-005"));
    assert!(!new("lab-a-006"));
}
