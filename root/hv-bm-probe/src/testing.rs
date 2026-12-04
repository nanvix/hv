// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the tests share: scratch directories, fixture trees, and the records that collectors wrote.

use std::path::{Path, PathBuf};
use std::{env, fs, process};

use serde_json::Value;

use crate::Ctx;
use crate::out::Out;
use crate::sys;

/// A new, empty directory for the test `test`.
pub fn scratch(test: &str) -> PathBuf {
    let dir = env::temp_dir().join(format!("hv-bm-probe-{test}-{}", process::id()));
    fs::remove_dir_all(&dir).ok();
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// Writes `contents` to the file at `path` under `root`, making its directories.
pub fn file(root: &Path, path: &str, contents: impl AsRef<[u8]>) {
    let path = sys::path(root, path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, contents).unwrap();
}

/// A context that reads the fixture tree `dir/root` and writes the records under `dir/out`.
pub fn ctx(dir: &Path) -> Ctx {
    Ctx {
        root: dir.join("root"),
        out: Out::new(dir.join("out")),
    }
}

/// The JSON record `name` that a collector wrote under `dir/out`.
pub fn json(dir: &Path, name: &str) -> Value {
    serde_json::from_str(&fs::read_to_string(dir.join("out").join(name)).unwrap()).unwrap()
}
