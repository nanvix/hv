// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;

use super::{exists, path, read, text};
use crate::testing::{file, scratch};

#[test]
fn reads_under_the_root() {
    let root = scratch("sys-root");
    assert_eq!(path(&root, "/sys/class"), root.join("sys/class"));
    file(&root, "/sys/class/x/name", "  name\n");
    assert_eq!(text(&root, "/sys/class/x/name").unwrap().unwrap(), "name");
    assert_eq!(
        read(&root, "sys/class/x/name").unwrap().unwrap(),
        b"  name\n"
    );
    assert!(exists(&root, "/sys/class/x").unwrap());
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn reads_a_missing_file_as_none_and_fails_on_others() {
    let root = scratch("sys-missing");
    file(&root, "/sys/class/x/binary", [0xff, 0xfe]);
    assert!(read(&root, "/sys/class/y/name").unwrap().is_none());
    assert!(!exists(&root, "/sys/class/y").unwrap());
    let error = format!("{:#}", text(&root, "/sys/class/x").unwrap_err());
    assert!(
        error.starts_with("failed to read /sys/class/x: "),
        "{error}"
    );
    let error = format!("{:#}", text(&root, "/sys/class/x/binary").unwrap_err());
    assert!(
        error.starts_with("/sys/class/x/binary doesn't hold text"),
        "{error}"
    );
    fs::remove_dir_all(root).unwrap();
}
