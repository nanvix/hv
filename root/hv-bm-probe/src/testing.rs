// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the tests share: scratch directories, fixture trees, fake CPUs, and the records that
//! collectors wrote.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::{env, fs, io, process};

use serde_json::Value;

use crate::Ctx;
use crate::cpu::Leaves;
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

/// The probe's record of QEMU's CPU 0 under TCG, `-cpu max` (fixtures/qemu-tcg-max).
pub fn qemu_dump() -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/qemu-tcg-max/cpu0.txt");
    fs::read_to_string(path).unwrap()
}

/// The leaves in `qemu_dump`, each line read as the probe writes it:
/// `   0x00000007 0x00: eax=0x00000002 ebx=0xf2bf27ef ecx=0x1b405f6e edx=0xbc18c410`.
pub fn qemu_leaves() -> Leaves {
    let hex = |field: &str| u32::from_str_radix(field.trim_start_matches("0x"), 16).unwrap();
    let line = |line: &str| {
        let (key, registers) = line.trim().split_once(": ").unwrap();
        let (leaf, subleaf) = key.split_once(' ').unwrap();
        let registers: Vec<u32> = (registers.split(' '))
            .map(|register| hex(register.split_once('=').unwrap().1))
            .collect();
        ((hex(leaf), hex(subleaf)), registers.try_into().unwrap())
    };
    qemu_dump().lines().map(line).collect()
}

/// `count` of QEMU's CPUs, as it numbers them with two threads per core: CPU 0's leaves, with CPU
/// `n`'s x2APIC ID, `n`, in leaf 01H's EBX[31:24] and leaf 0BH's EDX, where hv reads it.
pub fn qemu_cpus(count: u32) -> FakeCpu {
    let mut cpu = FakeCpu::default();
    for n in 0..count {
        for ((leaf, subleaf), mut registers) in qemu_leaves() {
            match leaf {
                0x1 => registers[1] = (registers[1] & 0x00ff_ffff) | (n << 24),
                0xb => registers[3] = n,
                _ => {}
            }
            cpu.leaves.insert((n, leaf, subleaf), registers);
        }
    }
    cpu
}
