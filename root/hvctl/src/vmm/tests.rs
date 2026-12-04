// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{OPENVMM, TESTVMM, command, pipe, stdin};
use crate::manifest::Manifest;
use std::fs::File;
use std::io::{ErrorKind, Read};
use std::os::fd::AsRawFd;

/// The program that runs the manifest's partition, and its arguments, joined by spaces.
fn run(manifest: &str) -> (&'static str, String) {
    let manifest = Manifest::parse(manifest, "test").unwrap();
    let (program, args) = command(&manifest);
    let args: Vec<_> = args
        .into_iter()
        .map(|arg| arg.into_string().unwrap())
        .collect();
    (program, args.join(" "))
}

#[test]
fn runs_a_flat_payload_on_hv_testvmm() {
    let manifest = r#"
vmm = "testvmm"
memory_mib = 16
args = ["--verbose"]
[boot]
mode = "flat"
image = "/usr/lib/hv/payloads/hello.bin"
"#;
    let args = "--memory-mib 16 --verbose /usr/lib/hv/payloads/hello.bin";
    assert_eq!(run(manifest), (TESTVMM, args.to_owned()));
}

#[test]
fn boots_linux_directly_on_openvmm() {
    let manifest = r#"
vcpus = 2
memory_mib = 2048
[boot]
mode = "direct"
kernel = "/images/vmlinuz"
initrd = "/images/initramfs.img"
cmdline = "console=ttyS0"
[[disk]]
path = "/images/disk.raw"
read_only = true
[[nic]]
backend = "consomme"
"#;
    // The disk and the NIC are VMBus devices, which need `--hv`.
    let args = "--hypervisor hv --processors 2 --memory 2048MB --guest-shutdown-action exit \
        --guest-reset-action exit:3 --guest-crash-action exit:4 --com1 stderr \
        --kernel /images/vmlinuz --initrd /images/initramfs.img --cmdline console=ttyS0 --hv \
        --disk file:/images/disk.raw,ro --net consomme";
    assert_eq!(run(manifest), (OPENVMM, args.to_owned()));
    let (_, args) = run(&format!("args = [\"--hv\"]\n{manifest}"));
    assert_eq!(args.matches("--hv").count(), 1, "{args}");
    let (_, args) = run("memory_mib = 64\n[boot]\nmode = \"direct\"\nkernel = \"/images/vmlinuz\"");
    assert!(!args.contains("--hv"), "{args}");
}

#[test]
fn boots_uefi_on_openvmm() {
    let manifest = "memory_mib = 512\n[boot]\nmode = \"uefi\"\nfirmware = \"/images/msvm.fd\"";
    let (program, args) = run(manifest);
    assert_eq!(program, OPENVMM);
    // The firmware's APIC starts in x2APIC mode, unless `args` sets the mode itself.
    assert!(
        args.ends_with("--com1 stderr --uefi firmware=/images/msvm.fd --x2apic on"),
        "{args}"
    );
    for mode in [r#"["--x2apic", "off"]"#, r#"["--x2apic=supported"]"#] {
        let (_, args) = run(&format!("args = {mode}\n{manifest}"));
        assert_eq!(args.matches("--x2apic").count(), 1, "{args}");
        assert!(!args.contains("--x2apic on"), "{args}");
    }
}

#[test]
fn takes_the_backends_options_from_args() {
    let manifest = "memory_mib = 512\n[boot]\nmode = \"uefi\"\nfirmware = \"/images/msvm.fd\"";
    for backend in [
        r#"["--hypervisor", "hv:stimer_floor_ms=0"]"#,
        r#"["--hypervisor=hv:stimer_floor_ms=0"]"#,
    ] {
        let (_, args) = run(&format!("args = {backend}\n{manifest}"));
        assert_eq!(args.matches("--hypervisor").count(), 1, "{args}");
        assert!(args.starts_with("--processors 1 "), "{args}");
        assert!(args.ends_with("hv:stimer_floor_ms=0"), "{args}");
    }
}

#[test]
fn openvmms_stdin_never_ends() {
    // The pipe's write end survives exec, so the VMM that replaces hvctl holds it.
    let (_read, write) = pipe().unwrap();
    // SAFETY: `write` is an open descriptor.
    let flags = unsafe { libc::fcntl(write.as_raw_fd(), libc::F_GETFD) };
    assert_eq!(flags & libc::FD_CLOEXEC, 0);
    // With the write end held, a read of standard input finds no data, never the end.
    let read = stdin().unwrap();
    // SAFETY: `read` is an open descriptor.
    let flags = unsafe { libc::fcntl(read.as_raw_fd(), libc::F_GETFL) };
    // SAFETY: as above.
    let set = unsafe { libc::fcntl(read.as_raw_fd(), libc::F_SETFL, flags | libc::O_NONBLOCK) };
    assert_eq!(set, 0);
    let error = File::from(read).read(&mut [0; 1]).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::WouldBlock);
}
