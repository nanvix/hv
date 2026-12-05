// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The runner's files on a results volume, in a scratch directory of Cargo's target directory.

use std::fs;
use std::path::PathBuf;

use hv_bm::plan::Stage;
use hv_bm::records::{
    BootOutcome, BootRecord, WrittenBy, boot_dir, boots, lost_boot, start_run, this_boot, write,
    write_json,
};

/// An empty results volume of the test's own.
fn results(test: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("hv-bm")
        .join(test);
    fs::remove_dir_all(&dir).ok();
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn each_boot_gets_a_directory_of_its_own() {
    let results = results("boot-dirs");
    assert!(boots(&results).unwrap().is_empty());
    // Without hvloader's number, the runner makes the next one.
    assert_eq!(this_boot(&results, None).unwrap(), 0);
    assert_eq!(this_boot(&results, Some(7)).unwrap(), 7);
    assert_eq!(this_boot(&results, None).unwrap(), 8);
    fs::create_dir(results.join("boot").join("notes")).unwrap();
    write(&results.join("boot").join("0005"), b"not a boot").unwrap();
    assert_eq!(boots(&results).unwrap(), [0, 7, 8]);
    assert!(boot_dir(&results, 7).ends_with("boot/0007"));
    // Four digits hold the directories' numbers, so 9999 is the last.
    assert_eq!(this_boot(&results, Some(9999)).unwrap(), 9999);
    assert!(this_boot(&results, None).is_err());
    assert!(!results.join("boot").join("10000").exists());
}

#[test]
fn the_lost_boot_is_the_newest_without_its_record() {
    let results = results("lost");
    for seq in 0..4 {
        this_boot(&results, Some(seq)).unwrap();
    }
    for seq in [0, 1] {
        write(&boot_dir(&results, seq).join("boot.json"), b"{}").unwrap();
    }
    // Boot 2 never reached its runner; boot 3 is this one.
    assert_eq!(lost_boot(&results, 3).unwrap(), 2);
    write(&boot_dir(&results, 2).join("boot.json"), b"{}").unwrap();
    assert_eq!(lost_boot(&results, 3).unwrap(), 2);
}

#[test]
fn a_new_run_files_the_previous_runs_boots_away() {
    let results = results("new-run");
    for seq in 0..3 {
        this_boot(&results, Some(seq)).unwrap();
        write(&boot_dir(&results, seq).join("hvloader.log"), b"x").unwrap();
    }
    // Boot 2 is the new run's first: it becomes 0000, and the others move.
    start_run(&results, "lab-a", 2).unwrap();
    assert_eq!(boots(&results).unwrap(), [0]);
    let archive = results.join("runs").join("lab-a").join("boot");
    assert!(archive.join("0000").join("hvloader.log").is_file());
    assert!(archive.join("0001").is_dir() && !archive.join("0002").exists());
    // A run of the same name again keeps the first one's boots.
    this_boot(&results, Some(1)).unwrap();
    start_run(&results, "lab-a", 1).unwrap();
    assert!(
        results
            .join("runs")
            .join("lab-a-2")
            .join("boot")
            .join("0000")
            .is_dir()
    );
    assert!(archive.join("0001").is_dir());
}

#[test]
fn records_replace_their_files_whole() {
    let results = results("records");
    let path = results.join("state.json");
    write(&path, b"old").unwrap();
    write(&path, b"new").unwrap();
    assert_eq!(fs::read(&path).unwrap(), b"new");
    assert!(!results.join("state.json.tmp").exists());
    // The stick's ESP describes its builds.
    let efi_hv = results.join("EFI-hv");
    let variant = efi_hv.join("v").join("release");
    fs::create_dir_all(&variant).unwrap();
    let image = r#"{ "format": 1, "commit": "0123", "dirty": true }"#;
    write(&efi_hv.join("image.json"), image.as_bytes()).unwrap();
    let build = r#"{ "format": 1, "commit": "4567", "dirty": false, "profile": "release", "features": [] }"#;
    write(&variant.join("build.json"), build.as_bytes()).unwrap();
    let mut record = BootRecord::new("lab-a", 3, Stage::Hv, Some("release"), &efi_hv);
    record.step = Some("hv-release".to_owned());
    record.outcome = BootOutcome::HvStopped;
    record.reason = Some("hv refuses to start: the firmware lists no DMAR".to_owned());
    record.written_by = WrittenBy::NextBoot;
    write_json(&results.join("boot.json"), &record).unwrap();
    let json: serde_json::Value =
        serde_json::from_slice(&fs::read(results.join("boot.json")).unwrap()).unwrap();
    assert_eq!(
        (json["format"].as_u64(), json["seq"].as_u64()),
        (Some(1), Some(3))
    );
    assert_eq!(json["stage"], "hv");
    assert_eq!(json["fresh"], false);
    assert_eq!(json["outcome"], "hv-stopped");
    assert_eq!(json["written_by"], "next-boot");
    assert_eq!(
        json["image"],
        serde_json::json!({ "commit": "0123", "dirty": true })
    );
    assert_eq!(json["hv"]["profile"], "release");
    assert_eq!(json["start"], serde_json::Value::Null);
    // A native boot has no build of hv.
    let native = BootRecord::new("lab-a", 4, Stage::Native, None, &efi_hv);
    assert!(native.hv.is_none() && native.image.is_some());
    // A build in a format that the runner doesn't know, or without one, says nothing.
    for build in [
        build.replace("1,", "2,"),
        build.replace(r#""format": 1, "#, ""),
    ] {
        write(&variant.join("build.json"), build.as_bytes()).unwrap();
        let record = BootRecord::new("lab-a", 5, Stage::Hv, Some("release"), &efi_hv);
        assert!(record.hv.is_none() && record.image.is_some(), "{build}");
    }
}
