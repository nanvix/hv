// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;

use serde::Serialize;

use super::Out;
use crate::testing::scratch;

#[test]
fn writes_each_file_whole_in_new_directories() {
    let dir = scratch("out-files");
    let out = Out::new(dir.join("out"));
    out.text("a/b/c.txt", "first").unwrap();
    out.text("a/b/c.txt", "second").unwrap();
    assert_eq!(
        fs::read_to_string(dir.join("out/a/b/c.txt")).unwrap(),
        "second"
    );
    let names: Vec<_> = fs::read_dir(dir.join("out/a/b"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name())
        .collect();
    assert_eq!(names, ["c.txt"]);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn writes_json_with_its_format_first_and_a_last_newline() {
    #[derive(Serialize)]
    struct Record {
        cpu: u32,
    }
    let dir = scratch("out-json");
    let out = Out::new(dir.clone());
    out.json("r.json", &Record { cpu: 3 }).unwrap();
    let text = fs::read_to_string(dir.join("r.json")).unwrap();
    assert_eq!(text, "{\n  \"format\": 1,\n  \"cpu\": 3\n}\n");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn fails_where_a_file_takes_a_directorys_place() {
    let dir = scratch("out-error");
    let out = Out::new(dir.clone());
    out.text("a", "a file").unwrap();
    let error = out.bytes("a/b", b"").unwrap_err();
    assert!(
        format!("{error:#}").starts_with("failed to write "),
        "{error:#}"
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn clears_a_directory_of_records() {
    let dir = scratch("out-clear");
    let out = Out::new(dir.clone());
    out.text("a/b/c.txt", "c").unwrap();
    out.text("d.txt", "d").unwrap();
    out.clear("a").unwrap();
    out.clear("e").unwrap();
    assert!(!dir.join("a").exists() && dir.join("d.txt").exists());
    out.remove("d.txt").unwrap();
    out.remove("d.txt").unwrap();
    assert!(!dir.join("d.txt").exists());
    fs::remove_dir_all(dir).unwrap();
}
