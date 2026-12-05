// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The machine, read-only: its files, under a root that tests point at a fixture tree, and CPUID and
//! RDMSR on each of its logical CPUs, through `Cpu`, which tests fake. A file that doesn't exist
//! means the machine doesn't have what it would report, so it reads as `None`; any other failure is
//! an error, which names the file.

#[cfg(test)]
mod tests;

use std::collections::BTreeMap;
use std::fmt::Display;
use std::fs::{self, File};
use std::io::{self, ErrorKind, Read};
use std::os::unix::fs::{FileExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};

/// The list of the online logical CPUs.
const ONLINE: &str = "/sys/devices/system/cpu/online";

/// `path`, an absolute path on the machine, under `root`.
pub fn path(root: &Path, path: &str) -> PathBuf {
    root.join(path.trim_start_matches('/'))
}

/// The bytes of the file at `path` under `root`, or `None` if there's no such file.
pub fn read(root: &Path, path: &str) -> Result<Option<Vec<u8>>> {
    absent(fs::read(self::path(root, path))).with_context(|| format!("failed to read {path}"))
}

/// The text of the file at `path` under `root`, without the whitespace around it, or `None` if
/// there's no such file.
pub fn text(root: &Path, path: &str) -> Result<Option<String>> {
    let Some(bytes) = read(root, path)? else {
        return Ok(None);
    };
    let text = String::from_utf8(bytes).with_context(|| format!("{path} doesn't hold text"))?;
    Ok(Some(text.trim().to_owned()))
}

/// Whether there's a file or a directory at `path` under `root`.
pub fn exists(root: &Path, path: &str) -> Result<bool> {
    let metadata = absent(fs::metadata(self::path(root, path)));
    Ok(metadata
        .with_context(|| format!("failed to look up {path}"))?
        .is_some())
}

/// The last component of the target of the symbolic link at `path` under `root`, such as a
/// device's driver's name, or `None` if there's no such link.
pub fn link(root: &Path, path: &str) -> Result<Option<String>> {
    let target = absent(fs::read_link(self::path(root, path)));
    let target = target.with_context(|| format!("failed to read the link {path}"))?;
    Ok(target.and_then(|target| Some(target.file_name()?.to_string_lossy().into_owned())))
}

/// The names in the directory at `path` under `root`, sorted, or `None` if there's no such
/// directory.
pub fn list(root: &Path, path: &str) -> Result<Option<Vec<String>>> {
    let entries = absent(fs::read_dir(self::path(root, path)));
    let Some(entries) = entries.with_context(|| format!("failed to list {path}"))? else {
        return Ok(None);
    };
    let mut names = Vec::new();
    for entry in entries {
        let entry = entry.with_context(|| format!("failed to list {path}"))?;
        names.push(entry.file_name().to_string_lossy().into_owned());
    }
    names.sort();
    Ok(Some(names))
}

/// The messages in the kernel's log, oldest first, from `/dev/kmsg` under `root`, or `None` if
/// there's no such file. The probe reads the records that the log holds, without waiting for new
/// ones. Each record reads `<level>,<sequence>,<time>,<flags>;<message>`, and may go on with lines
/// that start with a space, which add the message's dictionary and which the probe leaves out.
pub fn kmsg(root: &Path) -> Result<Option<Vec<String>>> {
    const KMSG: &str = "/dev/kmsg";
    let mut options = File::options();
    options.read(true).custom_flags(libc::O_NONBLOCK);
    let file = absent(options.open(path(root, KMSG)));
    let Some(mut file) = file.with_context(|| format!("failed to open {KMSG}"))? else {
        return Ok(None);
    };
    // A read gives one record, of at most 8 KiB.
    let (mut log, mut record) = (Vec::new(), vec![0; 8192]);
    loop {
        match file.read(&mut record) {
            Ok(0) => break,
            Ok(read) => log.extend_from_slice(&record[..read]),
            Err(error) if error.kind() == ErrorKind::WouldBlock => break,
            // The kernel overwrote records before the probe read them, and goes on with the next.
            Err(error) if error.raw_os_error() == Some(libc::EPIPE) => {}
            Err(error) => return Err(error).with_context(|| format!("failed to read {KMSG}")),
        }
    }
    let log = String::from_utf8_lossy(&log);
    let records = log.lines().filter(|line| !line.starts_with(' '));
    let messages = records.filter_map(|record| Some(record.split_once(';')?.1.to_owned()));
    Ok(Some(messages.collect()))
}

/// `result`, with a missing file as `None`.
fn absent<T>(result: io::Result<T>) -> io::Result<Option<T>> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(error) if error.kind() == ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

/// The online logical CPUs, in order.
pub fn cpus(root: &Path) -> Result<Vec<u32>> {
    let list = text(root, ONLINE)?.with_context(|| format!("there's no {ONLINE}"))?;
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

/// `cpus`, ascending, as a list such as "0-3,8,10-11".
fn format_cpus(cpus: &[u32]) -> String {
    let mut ranges: Vec<(u32, u32)> = Vec::new();
    for &cpu in cpus {
        match ranges.last_mut() {
            Some((_, last)) if *last + 1 == cpu => *last = cpu,
            _ => ranges.push((cpu, cpu)),
        }
    }
    let range = |&(first, last): &(u32, u32)| match first == last {
        true => format!("{first}"),
        false => format!("{first}-{last}"),
    };
    ranges.iter().map(range).collect::<Vec<_>>().join(",")
}

/// The reads that failed on some CPUs, which a collector reports once it has written its records:
/// each failure once, with the CPUs that it happened on.
#[derive(Default)]
pub struct Failures(BTreeMap<String, Vec<u32>>);

impl Failures {
    /// Records that reading `what` failed on CPU `cpu`, with `error`.
    pub fn add(&mut self, cpu: u32, what: &str, error: impl Display) {
        self.0
            .entry(format!("{what} ({error})"))
            .or_default()
            .push(cpu);
    }

    /// Fails if a read failed, saying which, and on which CPUs.
    pub fn check(self) -> Result<()> {
        if self.0.is_empty() {
            return Ok(());
        }
        let failures = self.0.into_iter().map(|(failure, cpus)| {
            let s = if cpus.len() == 1 { "" } else { "s" };
            format!("{failure} on CPU{s} {}", format_cpus(&cpus))
        });
        bail!("failed to read {}", failures.collect::<Vec<_>>().join("; "))
    }
}

/// CPUID and RDMSR on a given logical CPU.
pub trait Cpu {
    /// CPUID's EAX, EBX, ECX, and EDX for `leaf` and `subleaf`, on CPU `cpu`.
    fn cpuid(&self, cpu: u32, leaf: u32, subleaf: u32) -> io::Result<[u32; 4]>;

    /// MSR `index` on CPU `cpu`, or `None` if the CPU doesn't have it: RDMSR faults.
    fn rdmsr(&self, cpu: u32, index: u32) -> io::Result<Option<u64>>;
}

/// The machine's own CPUs: CPUID runs on the CPU that the probe has pinned itself to, and RDMSR
/// through Linux's `msr` module, whose `/dev/cpu/<N>/msr` under `root` the probe only reads.
pub struct Native {
    pub root: PathBuf,
}

impl Cpu for Native {
    fn cpuid(&self, cpu: u32, leaf: u32, subleaf: u32) -> io::Result<[u32; 4]> {
        pin(cpu)?;
        let result = core::arch::x86_64::__cpuid_count(leaf, subleaf);
        Ok([result.eax, result.ebx, result.ecx, result.edx])
    }

    fn rdmsr(&self, cpu: u32, index: u32) -> io::Result<Option<u64>> {
        let device = format!("/dev/cpu/{cpu}/msr");
        let file = File::open(path(&self.root, &device)).map_err(|error| match error.kind() {
            ErrorKind::NotFound => {
                io::Error::other("no /dev/cpu/<N>/msr: is Linux's msr module loaded?")
            }
            _ => error,
        })?;
        let mut value = [0; 8];
        match file.read_exact_at(&mut value, index.into()) {
            Ok(()) => Ok(Some(u64::from_le_bytes(value))),
            // The module answers EIO when RDMSR faults.
            Err(error) if error.raw_os_error() == Some(libc::EIO) => Ok(None),
            Err(error) => Err(error),
        }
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
