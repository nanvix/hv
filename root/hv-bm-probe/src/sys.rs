// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The machine, read-only: its files, under a root that tests point at a fixture tree, and CPUID on
//! each of its logical CPUs, through `Cpu`, which tests fake.

#[cfg(test)]
mod tests;

use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};

/// The list of the online logical CPUs.
const ONLINE: &str = "/sys/devices/system/cpu/online";

/// `path`, an absolute path on the machine, under `root`.
pub fn path(root: &Path, path: &str) -> PathBuf {
    root.join(path.trim_start_matches('/'))
}

/// The bytes of the file at `path` under `root`.
pub fn read(root: &Path, path: &str) -> io::Result<Vec<u8>> {
    fs::read(self::path(root, path))
}

/// The text of the file at `path` under `root`, without the whitespace around it.
pub fn text(root: &Path, path: &str) -> io::Result<String> {
    let text = fs::read_to_string(self::path(root, path))?;
    Ok(text.trim().to_owned())
}

/// The online logical CPUs, in order.
pub fn cpus(root: &Path) -> Result<Vec<u32>> {
    let list = text(root, ONLINE).with_context(|| format!("failed to read {ONLINE}"))?;
    parse_cpus(&list).with_context(|| format!("{ONLINE} holds {list:?}, not a list of CPUs"))
}

/// The CPUs of a list such as "0-3,8,10-11", each below `CPU_SETSIZE`, so that the probe can pin
/// itself to each.
fn parse_cpus(list: &str) -> Option<Vec<u32>> {
    let mut cpus = Vec::new();
    for range in list.split(',') {
        let (first, last) = range.split_once('-').unwrap_or((range, range));
        let (first, last): (u32, u32) = (first.parse().ok()?, last.parse().ok()?);
        if first > last || last >= libc::CPU_SETSIZE as u32 {
            return None;
        }
        cpus.extend(first..=last);
    }
    Some(cpus)
}

/// CPUID on a given logical CPU.
pub trait Cpu {
    /// CPUID's EAX, EBX, ECX, and EDX for `leaf` and `subleaf`, on CPU `cpu`.
    fn cpuid(&self, cpu: u32, leaf: u32, subleaf: u32) -> io::Result<[u32; 4]>;
}

/// The machine's own CPUs: CPUID runs on the CPU that the probe has pinned itself to.
pub struct Native;

impl Cpu for Native {
    fn cpuid(&self, cpu: u32, leaf: u32, subleaf: u32) -> io::Result<[u32; 4]> {
        pin(cpu)?;
        let result = core::arch::x86_64::__cpuid_count(leaf, subleaf);
        Ok([result.eax, result.ebx, result.ecx, result.edx])
    }
}

/// Moves the probe, which runs one thread, to CPU `cpu`: Linux moves a thread off the CPUs that
/// its new affinity leaves out before `sched_setaffinity` returns. The probe stays on the last CPU
/// it reads.
fn pin(cpu: u32) -> io::Result<()> {
    if cpu >= libc::CPU_SETSIZE as u32 {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    // SAFETY: Zeros are an empty CPU set.
    let mut set: libc::cpu_set_t = unsafe { std::mem::zeroed() };
    // SAFETY: `cpu` is below CPU_SETSIZE.
    unsafe { libc::CPU_SET(cpu as usize, &mut set) };
    // SAFETY: `set` is a CPU set of its size, and 0 names the calling thread.
    let result = unsafe { libc::sched_setaffinity(0, size_of::<libc::cpu_set_t>(), &set) };
    if result != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}
