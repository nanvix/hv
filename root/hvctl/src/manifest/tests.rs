// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::path::Path;

use super::{Boot, MAX_RESTARTS, Manifest, OnReset, Vmm, check_name};

/// The child of PLAN.md §4.9's example.
const LINUX: &str = r#"
name = "linux1"
vcpus = 2
memory_mib = 2048
vp_cpus = "4-5"
[boot]
mode = "direct"
kernel = "/var/lib/hv/images/child/vmlinuz"
initrd = "/var/lib/hv/images/child/initramfs.img"
cmdline = "console=ttyS0"
[[disk]]
path = "/var/lib/hv/images/child/disk.raw"
read_only = true
[[nic]]
backend = "consomme"
"#;

/// A flat payload's boot section.
const FLAT: &str = "[boot]\nmode = \"flat\"\nimage = \"/usr/lib/hv/payloads/hello.bin\"";

#[test]
fn parses_a_linux_child() {
    let manifest = Manifest::parse(LINUX, "linux1").unwrap();
    assert_eq!(manifest.name(), "linux1");
    assert_eq!(manifest.vmm, Vmm::Openvmm);
    assert_eq!((manifest.vcpus, manifest.memory_mib), (2, 2048));
    assert_eq!(manifest.vp_cpus().unwrap(), Some(vec![4, 5]));
    let Boot::Direct {
        initrd, cmdline, ..
    } = &manifest.boot
    else {
        panic!("{:?} isn't a direct boot", manifest.boot);
    };
    assert_eq!(
        initrd.as_deref(),
        Some("/var/lib/hv/images/child/initramfs.img".as_ref())
    );
    assert_eq!(cmdline.as_deref(), Some("console=ttyS0"));
    let (disk, nic) = (&manifest.disks[0], &manifest.nics[0]);
    assert_eq!(disk.path, Path::new("/var/lib/hv/images/child/disk.raw"));
    assert!(disk.read_only);
    assert_eq!(nic.backend, "consomme");
}

#[test]
fn defaults_the_name_and_the_vcpus() {
    let text = format!("vmm = \"testvmm\"\nmemory_mib = 16\n{FLAT}");
    let manifest = Manifest::parse(&text, "hello").unwrap();
    assert_eq!((manifest.name(), manifest.vcpus), ("hello", 1));
    assert_eq!(manifest.vp_cpus().unwrap(), None);
    assert!(!manifest.autostart);
    assert_eq!(
        (manifest.on_reset, manifest.restarts()),
        (OnReset::Stop, None)
    );
}

#[test]
fn restarts_on_reset_only_when_asked() {
    let restart = format!("on_reset = \"restart\"\n{LINUX}");
    let manifest = Manifest::parse(&restart, "linux1").unwrap();
    assert_eq!(manifest.restarts(), Some(MAX_RESTARTS));
    let limited = format!("on_reset = \"restart\"\nmax_restarts = 2\n{LINUX}");
    assert_eq!(
        Manifest::parse(&limited, "linux1").unwrap().restarts(),
        Some(2)
    );
    let stop = format!("on_reset = \"stop\"\n{LINUX}");
    assert_eq!(Manifest::parse(&stop, "linux1").unwrap().restarts(), None);
}

#[test]
fn reads_cpu_lists() {
    let text = format!("vmm = \"testvmm\"\nmemory_mib = 16\nvp_cpus = \"8, 1-3,2\"\n{FLAT}");
    let manifest = Manifest::parse(&text, "hello").unwrap();
    assert_eq!(manifest.vp_cpus().unwrap(), Some(vec![1, 2, 3, 8]));
}

#[test]
fn rejects_invalid_manifests() {
    let testvmm = "vmm = \"testvmm\"\nmemory_mib = 16";
    let relative = "[boot]\nmode = \"flat\"\nimage = \"hello.bin\"";
    let cases = [
        (format!("memory_mib = 16\n{FLAT}"), "OpenVMM boots"),
        (
            format!("{testvmm}\n{}", &LINUX[LINUX.find("[boot]").unwrap()..]),
            "only flat",
        ),
        (format!("{testvmm}\nvcpus = 2\n{FLAT}"), "one VP"),
        (format!("{testvmm}\n{relative}"), "absolute path"),
        (
            format!("{testvmm}\nvp_cpus = \"3-1\"\n{FLAT}"),
            "invalid CPU list",
        ),
        (
            format!("{testvmm}\nvp_cpus = \"4096\"\n{FLAT}"),
            "invalid CPU list",
        ),
        (format!("{testvmm}\ncolor = 1\n{FLAT}"), "unknown field"),
        (
            format!("{testvmm}\nname = \"a b\"\n{FLAT}"),
            "invalid partition name",
        ),
        (
            format!("vmm = \"testvmm\"\n{FLAT}"),
            "missing field `memory_mib`",
        ),
        (
            "memory_mib = 64\n[boot]\nmode = \"uefi\"".to_owned(),
            "missing field `firmware`",
        ),
        (
            LINUX.replace("disk.raw", "disk.raw,ro"),
            "OpenVMM's options reserve",
        ),
        (
            format!("args = [\"--hypervisor\", \"hvf\"]\n{LINUX}"),
            "hv backend only",
        ),
        (
            format!("args = [\"--hypervisor\"]\n{LINUX}"),
            "--hypervisor has no value",
        ),
        (
            format!("args = [\"--hypervisor=hv\", \"--hypervisor\", \"hv\"]\n{LINUX}"),
            "--hypervisor twice",
        ),
        (
            format!("max_restarts = 2\n{LINUX}"),
            "max_restarts needs on_reset",
        ),
        (
            format!("on_reset = \"restart\"\nmax_restarts = 0\n{LINUX}"),
            "max_restarts must be 1 to 100",
        ),
        (format!("on_reset = \"reboot\"\n{LINUX}"), "unknown variant"),
    ];
    for (text, error) in cases {
        let message = format!("{:#}", Manifest::parse(&text, "test").unwrap_err());
        assert!(message.contains(error), "{message}");
    }
}

#[test]
fn checks_partition_names() {
    for name in ["a", "linux-1", "Child_2"] {
        check_name(name).unwrap();
    }
    for name in ["", "-a", "a.b", "a/b", &"a".repeat(65)] {
        check_name(name).unwrap_err();
    }
}
