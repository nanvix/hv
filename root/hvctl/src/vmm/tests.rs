// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{OPENVMM, TESTVMM, command};
use crate::manifest::Manifest;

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
    let args = "--hypervisor hv --processors 2 --memory 2048MB --com1 stderr \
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
    assert!(
        args.ends_with("--com1 stderr --uefi firmware=/images/msvm.fd"),
        "{args}"
    );
}
