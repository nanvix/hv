// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The self-update's commit and its recovery, and its check of a new run, on a stick of the test's
//! own, in a scratch directory of Cargo's target directory.

use std::fs;
use std::path::{Path, PathBuf};

use hv_bm::plan::Plan;
use hv_bm::state::State;
use hv_bm::update::{Stick, commit, new_run, recover, staging};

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

/// Stages `data` for the file at `path`, as an update's download does.
fn stage(path: &Path, data: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(staging(path), data).unwrap();
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap()
}

#[test]
fn a_commit_puts_the_staged_files_in_place() {
    let (results, esp) = volumes("commit");
    let stick = Stick {
        results: &results,
        esp: &esp,
    };
    let (elf, crash) = (
        stick.target("EFI/hv/v/release/hv.elf"),
        stick.target("EFI/hv/v/test-crash/hv.toml"),
    );
    let plan = stick.target("plan.toml");
    assert_eq!(plan, results.join("plan.toml"));
    fs::write(&elf, "old").unwrap();
    fs::write(&plan, "old plan").unwrap();
    stage(&elf, "new");
    stage(&crash, "crash");
    stage(&plan, "new plan");
    stage(&results.join("manifest.toml"), "manifest");
    commit(&stick, "lab-a-002").unwrap();
    assert_eq!(read(&elf), "new");
    assert_eq!(read(&crash), "crash");
    assert_eq!(read(&plan), "new plan");
    assert_eq!(read(&results.join("manifest.toml")), "manifest");
    for path in [&elf, &crash, &plan] {
        assert!(!staging(path).exists(), "{}", path.display());
    }
    assert!(!results.join("update.commit").exists());
}

#[test]
fn recovery_finishes_a_marked_commit_or_drops_a_download() {
    let (results, esp) = volumes("recover");
    let stick = Stick {
        results: &results,
        esp: &esp,
    };
    let (elf, toml) = (
        stick.target("EFI/hv/v/release/hv.elf"),
        stick.target("EFI/hv/v/release/hv.toml"),
    );
    let plan = stick.target("plan.toml");
    fs::write(&plan, "old plan").unwrap();
    // A reset cut a commit short, once it had marked it and renamed hv.elf.
    fs::write(&elf, "new").unwrap();
    stage(&toml, "new toml");
    stage(&plan, "new plan");
    fs::write(results.join("update.commit"), "lab-a-002\n").unwrap();
    recover(&stick).unwrap();
    assert_eq!(
        (read(&elf), read(&toml), read(&plan)),
        (
            "new".to_owned(),
            "new toml".to_owned(),
            "new plan".to_owned()
        )
    );
    assert!(!results.join("update.commit").exists());
    assert!(!staging(&toml).exists() && !staging(&plan).exists());
    // Without the mark, the staged files are a download's that didn't finish, and nothing changes.
    stage(&elf, "partial");
    stage(&plan, "next plan");
    recover(&stick).unwrap();
    assert_eq!(
        (read(&elf), read(&plan)),
        ("new".to_owned(), "new plan".to_owned())
    );
    assert!(!staging(&elf).exists() && !staging(&plan).exists());
    // A file among the variants' directories is no variant, and holds nothing to recover.
    fs::write(esp.join("EFI/hv/v/notes.txt"), "notes").unwrap();
    recover(&stick).unwrap();
    // A stick with nothing staged, and without variants, has nothing to recover.
    let (results, esp) = volumes("recover-empty");
    fs::remove_dir_all(esp.join("EFI")).unwrap();
    let empty = Stick {
        results: &results,
        esp: &esp,
    };
    recover(&empty).unwrap();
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
