// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VMM that runs a partition, and its command line.

use std::ffi::OsString;
use std::path::Path;

use crate::manifest::{Boot, Manifest};

/// hv-testvmm, from hv-tools.
pub const TESTVMM: &str = "/usr/bin/hv-testvmm";
/// OpenVMM, from openvmm-hv.
pub const OPENVMM: &str = "/usr/bin/openvmm";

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
    // The guest's COM1 goes to the journal, through the service's stderr.
    let common = [
        "--hypervisor",
        "hv",
        "--processors",
        &processors,
        "--memory",
        &memory,
    ];
    let mut args: Vec<OsString> = (common.iter().chain(&["--com1", "stderr"]))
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

#[cfg(test)]
mod tests;
