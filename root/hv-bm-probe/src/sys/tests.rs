// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;

use super::{
    Cpu, Failures, Native, ONLINE, cpus, exists, kmsg, link, list, parse_cpus, path, read, text,
};
use crate::testing::{file, scratch};

#[test]
fn reads_under_the_root() {
    let root = scratch("sys-root");
    assert_eq!(path(&root, "/sys/class"), root.join("sys/class"));
    file(&root, "/sys/class/x/name", "  name\n");
    assert_eq!(text(&root, "/sys/class/x/name").unwrap().unwrap(), "name");
    assert_eq!(
        read(&root, "sys/class/x/name").unwrap().unwrap(),
        b"  name\n"
    );
    assert!(exists(&root, "/sys/class/x").unwrap());
    file(&root, "/sys/class/a/name", "a\n");
    assert_eq!(list(&root, "/sys/class").unwrap().unwrap(), ["a", "x"]);
    assert!(list(&root, "/sys/none").unwrap().is_none());
    std::os::unix::fs::symlink(
        "../../bus/pci/drivers/e1000e",
        root.join("sys/class/a/driver"),
    )
    .unwrap();
    assert_eq!(
        link(&root, "/sys/class/a/driver").unwrap().as_deref(),
        Some("e1000e")
    );
    assert!(link(&root, "/sys/class/x/driver").unwrap().is_none());
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn reads_a_missing_file_as_none_and_fails_on_others() {
    let root = scratch("sys-missing");
    file(&root, "/sys/class/x/binary", [0xff, 0xfe]);
    assert!(read(&root, "/sys/class/y/name").unwrap().is_none());
    assert!(!exists(&root, "/sys/class/y").unwrap());
    let error = format!("{:#}", text(&root, "/sys/class/x").unwrap_err());
    assert!(
        error.starts_with("failed to read /sys/class/x: "),
        "{error}"
    );
    let error = format!("{:#}", text(&root, "/sys/class/x/binary").unwrap_err());
    assert!(
        error.starts_with("/sys/class/x/binary doesn't hold text"),
        "{error}"
    );
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn lists_the_online_cpus() {
    let root = scratch("sys-cpus");
    let error = format!("{:#}", cpus(&root).unwrap_err());
    assert_eq!(error, format!("there's no {ONLINE}"));
    file(&root, ONLINE, "0-1\n");
    assert_eq!(cpus(&root).unwrap(), [0, 1]);
    file(&root, ONLINE, "all\n");
    let error = format!("{:#}", cpus(&root).unwrap_err());
    assert!(
        error.ends_with("holds \"all\", not a list of CPUs"),
        "{error}"
    );
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn parses_lists_of_cpus() {
    assert_eq!(parse_cpus("0"), Some(vec![0]));
    assert_eq!(parse_cpus("0-3,8,10-11"), Some(vec![0, 1, 2, 3, 8, 10, 11]));
    assert_eq!(parse_cpus("1023"), Some(vec![1023]));
    for invalid in ["", "3-1", "0-", "0,,1", "0-x", " 0", "0-1024"] {
        assert_eq!(parse_cpus(invalid), None, "{invalid:?}");
    }
}

#[test]
fn reads_an_msr_at_its_index_in_the_cpus_msr_file() {
    let root = scratch("sys-msr");
    let mut msrs = vec![0; 0x18];
    msrs[0x10..].copy_from_slice(&0x1122_3344_5566_7788u64.to_le_bytes());
    file(&root, "/dev/cpu/1/msr", msrs);
    let native = Native { root: root.clone() };
    assert_eq!(native.rdmsr(1, 0x10).unwrap(), Some(0x1122_3344_5566_7788));
    assert!(native.rdmsr(1, 0x14).is_err());
    let error = native.rdmsr(2, 0x10).unwrap_err().to_string();
    assert_eq!(error, "no /dev/cpu/<N>/msr: is Linux's msr module loaded?");
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn reports_each_failure_once_with_its_cpus() {
    assert!(Failures::default().check().is_ok());
    let mut failures = Failures::default();
    for cpu in [0, 1, 2, 3, 8, 10, 11] {
        failures.add(cpu, "MSR 0x3a", "no device");
    }
    failures.add(5, "CPUID", "Invalid argument");
    let error = failures.check().unwrap_err().to_string();
    let expected = "failed to read CPUID (Invalid argument) on CPU 5; MSR 0x3a (no device) on CPUs \
                    0-3,8,10-11";
    assert_eq!(error, expected);
}

#[test]
fn reads_the_kernels_log_without_the_messages_dictionaries() {
    let root = scratch("sys-kmsg");
    assert!(kmsg(&root).unwrap().is_none());
    let log =
        "6,1,10,-;first\n SUBSYSTEM=pci\n DEVICE=+pci:0000:00:1f.4\n4,2,20,c;second; and more\n";
    file(&root, "/dev/kmsg", log);
    assert_eq!(kmsg(&root).unwrap().unwrap(), ["first", "second; and more"]);
    fs::remove_dir_all(root).unwrap();
}
