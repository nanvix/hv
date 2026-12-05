// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the tests share: scratch directories, fixture trees, fake CPUs, and the records that
//! collectors wrote.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::{env, fs, io, process};

use serde_json::Value;

use crate::Ctx;
use crate::out::Out;
use crate::sys::{self, Cpu};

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

/// A context that reads the fixture tree `dir/root`, on CPUs that have no leaves, and writes the
/// records under `dir/out`.
pub fn ctx(dir: &Path) -> Ctx {
    Ctx {
        root: dir.join("root"),
        out: Out::new(dir.join("out")),
        cpu: Box::new(FakeCpu::default()),
    }
}

/// The JSON record `name` that a collector wrote under `dir/out`.
pub fn json(dir: &Path, name: &str) -> Value {
    serde_json::from_str(&fs::read_to_string(dir.join("out").join(name)).unwrap()).unwrap()
}

/// CPUs as a test describes them: each one's CPUID leaves, by CPU, leaf, and subleaf, which read as
/// zeros where the test gives none, and its MSRs, by CPU and index, where RDMSR of any other faults.
/// CPUID and RDMSR fail on the CPUs in `broken`.
#[derive(Default)]
pub struct FakeCpu {
    pub leaves: BTreeMap<(u32, u32, u32), [u32; 4]>,
    pub msrs: BTreeMap<(u32, u32), u64>,
    pub broken: Vec<u32>,
}

impl Cpu for FakeCpu {
    fn cpuid(&self, cpu: u32, leaf: u32, subleaf: u32) -> io::Result<[u32; 4]> {
        if self.broken.contains(&cpu) {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        let registers = self.leaves.get(&(cpu, leaf, subleaf));
        Ok(registers.copied().unwrap_or_default())
    }

    fn rdmsr(&self, cpu: u32, index: u32) -> io::Result<Option<u64>> {
        if self.broken.contains(&cpu) {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        Ok(self.msrs.get(&(cpu, index)).copied())
    }
}
