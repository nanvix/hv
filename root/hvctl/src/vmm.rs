// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VMM that runs a partition, and its command line.

use std::ffi::OsString;
use std::io;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::path::Path;

use crate::manifest::{Boot, Manifest};

/// hv-testvmm, from hv-tools.
pub const TESTVMM: &str = "/usr/bin/hv-testvmm";
/// OpenVMM, from openvmm-hv.
pub const OPENVMM: &str = "/usr/bin/openvmm";
/// OpenVMM's exit status when the guest resets, and when it triple-faults: the partition's service
/// fails with it, as `hvctl list` shows.
pub const RESET_STATUS: u8 = 3;
pub const CRASH_STATUS: u8 = 4;

/// The program that runs the partition, and its arguments.
pub fn command(manifest: &Manifest) -> (&'static str, Vec<OsString>) {
    let mut boot: Vec<OsString> = Vec::new();
    match &manifest.boot {
        Boot::Flat { image } => return (TESTVMM, testvmm(manifest, image)),
        Boot::Direct {
            kernel,
            initrd,
            cmdline,
        } => {
            boot.extend(["--kernel".into(), kernel.into()]);
            if let Some(initrd) = initrd {
                boot.extend(["--initrd".into(), initrd.into()]);
            }
            if let Some(cmdline) = cmdline {
                boot.extend(["--cmdline".into(), cmdline.into()]);
            }
            // Disks and NICs are VMBus devices, which need the HV#1 interface: OpenVMM enables it
            // by default for UEFI boots only.
            let vmbus = !manifest.disks.is_empty() || !manifest.nics.is_empty();
            if vmbus && !manifest.args.iter().any(|arg| arg == "--hv") {
                boot.push("--hv".into());
            }
        }
        Boot::Uefi { firmware } => {
            let firmware = format!("firmware={}", firmware.display());
            boot.extend(["--uefi".into(), firmware.into()]);
            // The firmware's APIC starts in x2APIC mode, so that its accesses, such as each timer
            // tick's EOI, are MSR exits rather than MMIO that the VMM decodes and emulates. Each
            // tick then costs the firmware fewer and cheaper exits, and a tick that takes longer
            // than the timer's period lets the next one nest (docs/hvctl.md).
            let mode_set = manifest
                .args
                .iter()
                .any(|arg| arg == "--x2apic" || arg.starts_with("--x2apic="));
            if !mode_set {
                boot.extend(["--x2apic".into(), "on".into()]);
            }
        }
    }
    (OPENVMM, openvmm(manifest, boot))
}

/// hv-testvmm's arguments for a flat payload.
fn testvmm(manifest: &Manifest, image: &Path) -> Vec<OsString> {
    let mut args = vec![
        "--memory-mib".into(),
        manifest.memory_mib.to_string().into(),
    ];
    args.extend(manifest.args.iter().map(OsString::from));
    args.push(image.into());
    args
}

/// OpenVMM's arguments, with `boot`'s.
fn openvmm(manifest: &Manifest, boot: Vec<OsString>) -> Vec<OsString> {
    let processors = manifest.vcpus.to_string();
    let memory = format!("{}MB", manifest.memory_mib);
    let reset = format!("exit:{RESET_STATUS}");
    let crash = format!("exit:{CRASH_STATUS}");
    // The partition's service ends with the guest, instead of keeping a stopped VM: OpenVMM exits
    // with 0 when the guest powers off, and with RESET_STATUS or CRASH_STATUS when it resets or
    // triple-faults.
    let common = [
        "--processors",
        &processors,
        "--memory",
        &memory,
        "--guest-shutdown-action",
        "exit",
        "--guest-reset-action",
        &reset,
        "--guest-crash-action",
        &crash,
    ];
    // `args` may name the hv backend itself, to give it options (docs/hvctl.md).
    let backend: &[&str] = match manifest.hypervisor() {
        Ok(Some(_)) => &[],
        _ => &["--hypervisor", "hv"],
    };
    // The guest's COM1 goes to the journal, through the service's stderr.
    let mut args: Vec<OsString> = (backend.iter().chain(&common).chain(&["--com1", "stderr"]))
        .map(OsString::from)
        .collect();
    args.extend(boot);
    for disk in &manifest.disks {
        let flags = if disk.read_only { ",ro" } else { "" };
        let disk = format!("file:{}{flags}", disk.path.display());
        args.extend(["--disk".into(), disk.into()]);
    }
    for nic in &manifest.nics {
        args.extend(["--net".into(), (&nic.backend).into()]);
    }
    args.extend(manifest.args.iter().map(OsString::from));
    args
}

/// OpenVMM's standard input: a pipe whose write end the VMM inherits too, so that the pipe never
/// ends. OpenVMM stops the VM once its standard input ends, which a service's /dev/null does at
/// once, and it doesn't read the pipe's write end, which it holds without knowing it.
pub fn stdin() -> io::Result<OwnedFd> {
    let (read, write) = pipe()?;
    // Only standard input needs the read end, which `Command` duplicates there.
    // SAFETY: `read` is an open descriptor that this function owns.
    if unsafe { libc::fcntl(read.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC) } != 0 {
        return Err(io::Error::last_os_error());
    }
    // The write end stays open in hvctl, which the VMM replaces: it's the VMM's from then on.
    std::mem::forget(write);
    Ok(read)
}

/// A pipe, read end first, whose descriptors stay open across exec.
fn pipe() -> io::Result<(OwnedFd, OwnedFd)> {
    let mut fds = [0; 2];
    // SAFETY: `fds` has room for the two descriptors that pipe(2) returns.
    if unsafe { libc::pipe(fds.as_mut_ptr()) } != 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: pipe(2) returned two new descriptors, which nothing else owns.
    Ok(unsafe { (OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1])) })
}

#[cfg(test)]
mod tests;
