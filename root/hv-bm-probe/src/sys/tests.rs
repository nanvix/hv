// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;

use super::{path, read, text};
use crate::testing::{file, scratch};

#[test]
fn reads_under_the_root() {
    let root = scratch("sys-root");
    assert_eq!(path(&root, "/sys/class"), root.join("sys/class"));
    file(&root, "/sys/class/x/name", "  name\n");
    assert_eq!(text(&root, "/sys/class/x/name").unwrap(), "name");
    assert_eq!(read(&root, "sys/class/x/name").unwrap(), b"  name\n");
    assert!(read(&root, "/sys/class/x/other").is_err());
    fs::remove_dir_all(root).unwrap();
}
