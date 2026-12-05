// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The runner's files on a results volume, in a scratch directory of Cargo's target directory.

use std::fs;
use std::path::PathBuf;

use hv_bm::plan::Stage;
use hv_bm::records::{
    BootOutcome, BootRecord, WrittenBy, boot_dir, boots, finish_runs, start_run, this_boot, write,
    write_from, write_json,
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
    // A file where the next directory goes isn't one.
    write(&results.join("boot").join("0009"), b"not a boot").unwrap();
    assert!(this_boot(&results, None).is_err());
    // Four digits hold the directories' numbers, so 9999 is the last.
    assert_eq!(this_boot(&results, Some(9999)).unwrap(), 9999);
    assert!(this_boot(&results, None).is_err());
    assert!(!results.join("boot").join("10000").exists());
}

#[test]
fn a_new_run_files_the_previous_runs_boots_away() {
    let results = results("new-run");
    for seq in 0..3 {
        this_boot(&results, Some(seq)).unwrap();
        write(&boot_dir(&results, seq).join("hvloader.log"), b"x").unwrap();
    }
    // Boot 2 is the new run's first: it becomes 0000, and the others move to an archive, which is
    // partial until the new run's state is written.
    start_run(&results, "lab-a", 2).unwrap();
    assert_eq!(boots(&results).unwrap(), [0]);
    let runs = results.join("runs");
    assert_eq!(boots(&runs.join("lab-a.partial")).unwrap(), [0, 1]);
    finish_runs(&results).unwrap();
    assert!(!runs.join("lab-a.partial").exists());
    let archive = runs.join("lab-a").join("boot");
    assert!(archive.join("0000").join("hvloader.log").is_file());
    assert_eq!(boots(&runs.join("lab-a")).unwrap(), [0, 1]);
    // A run of the same name again keeps the first one's boots.
    this_boot(&results, Some(1)).unwrap();
    start_run(&results, "lab-a", 1).unwrap();
    finish_runs(&results).unwrap();
    assert_eq!(boots(&runs.join("lab-a-2")).unwrap(), [0]);
    assert_eq!(boots(&runs.join("lab-a")).unwrap(), [0, 1]);
    // With no boot but this one, there's nothing to archive.
    start_run(&results, "lab-b", 0).unwrap();
    finish_runs(&results).unwrap();
    assert!(!runs.join("lab-b").exists());
    assert_eq!(boots(&results).unwrap(), [0]);
}

#[test]
fn a_start_that_a_reset_cut_short_resumes_its_archive() {
    let results = results("cut-short");
    for seq in 0..6 {
        this_boot(&results, Some(seq)).unwrap();
    }
    // Boot 5 started a new run, and a reset cut it short once it had moved boots 0 to 2.
    let partial = results.join("runs").join("lab-a.partial");
    fs::create_dir_all(partial.join("boot")).unwrap();
    for seq in 0..3 {
        fs::rename(boot_dir(&results, seq), boot_dir(&partial, seq)).unwrap();
    }
    // Boot 6 resumes the same archive, which boot 5 joins.
    this_boot(&results, Some(6)).unwrap();
    start_run(&results, "lab-a", 6).unwrap();
    assert_eq!(boots(&partial).unwrap(), [0, 1, 2, 3, 4, 5]);
    assert_eq!(boots(&results).unwrap(), [0]);
    // A reset cuts boot 6 short too, once it's 0000. The next boot joins it after the archive's last.
    write(&boot_dir(&results, 0).join("hvloader.log"), b"boot 6").unwrap();
    this_boot(&results, Some(1)).unwrap();
    start_run(&results, "lab-a", 1).unwrap();
    finish_runs(&results).unwrap();
    let archive = results.join("runs").join("lab-a");
    assert_eq!(boots(&archive).unwrap(), [0, 1, 2, 3, 4, 5, 6]);
    let log = fs::read(boot_dir(&archive, 6).join("hvloader.log")).unwrap();
    assert_eq!(log, b"boot 6");
    assert_eq!(boots(&results).unwrap(), [0]);
    assert!(!results.join("runs").join("lab-a-2").exists());
    // Past the archive's last number, a cut-short boot stays where it is.
    let partial = results.join("runs").join("lab-b.partial");
    fs::create_dir_all(boot_dir(&partial, 0)).unwrap();
    fs::create_dir_all(boot_dir(&partial, 9999)).unwrap();
    this_boot(&results, Some(1)).unwrap();
    assert!(start_run(&results, "lab-b", 1).is_err());
    assert_eq!(boots(&results).unwrap(), [0, 1]);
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

#[test]
fn records_can_stream_into_their_files() {
    use std::io::{self, Write};

    let results = results("streamed");
    let path = results.join("journal.txt");
    write_from(&path, |mut file| file.write_all(b"streamed")).unwrap();
    assert_eq!(fs::read_to_string(&path).unwrap(), "streamed");
    // A fill that fails leaves the file as it was, and nothing staged.
    let failed = write_from(&path, |mut file| {
        file.write_all(b"half")?;
        Err(io::Error::other("cut"))
    });
    assert!(failed.is_err());
    assert_eq!(fs::read_to_string(&path).unwrap(), "streamed");
    assert!(!results.join("journal.txt.tmp").exists());
}
