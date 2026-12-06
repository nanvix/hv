// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;

use super::{
    BUILD_ARGS, checkout, configs, hides_loop_devices, lock, publish_minimal, read_minimal,
    rpm_dir, submodule_head, tag,
};

/// A fresh directory for `test` under the system's temporary directory.
fn scratch(test: &str) -> PathBuf {
    let dir = env::temp_dir().join(format!("hv-xtask-{test}-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn the_tag_digests_the_dockerfile_and_the_build_arguments() {
    // printf 'FROM scratch\nA=1\nB=x@y\n' | sha256sum
    let args = ["A=1".to_owned(), "B=x@y".to_owned()];
    assert_eq!(tag(b"FROM scratch\n", &args), "hv-build:605f7fdf0fdc");
}

#[test]
fn every_dockerfile_argument_has_a_pin() {
    let dockerfile = Path::new(env!("CARGO_MANIFEST_DIR")).join("../docker/Dockerfile");
    let dockerfile = fs::read_to_string(dockerfile).unwrap();
    let declared: BTreeSet<_> = (dockerfile.lines())
        .filter_map(|line| line.trim().strip_prefix("ARG "))
        .map(|arg| arg.split(['=', ' ']).next().unwrap())
        .collect();
    let passed: BTreeSet<_> = BUILD_ARGS.iter().map(|(name, _)| *name).collect();
    assert_eq!(declared, passed);
}

#[test]
fn the_configs_are_the_yaml_files_in_order() {
    let dir = scratch("configs");
    for file in ["root.yaml", "child.yaml", "notes.md", "root.yaml.orig"] {
        fs::write(dir.join(file), "").unwrap();
    }
    fs::create_dir(dir.join("old.yaml")).unwrap();
    assert_eq!(configs(&dir).unwrap(), ["child", "root"]);
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_config_directory_without_yaml_files_is_an_error() {
    let dir = scratch("no-configs");
    fs::write(dir.join("README.md"), "").unwrap();
    assert!(configs(&dir).is_err());
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn an_rpm_directory_holds_its_rpms_itself() {
    let dir = scratch("rpms");
    // The cache's layout, a directory for each package, isn't the artifact's flat one.
    fs::create_dir(dir.join("kernel-hv")).unwrap();
    fs::write(dir.join("kernel-hv").join("kernel-hv.rpm"), "").unwrap();
    fs::write(dir.join("README.md"), "").unwrap();
    assert!(rpm_dir(&dir).is_err());
    fs::write(dir.join("hv-tools.rpm"), "").unwrap();
    assert!(rpm_dir(&dir).unwrap().is_absolute());
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn the_minimal_child_needs_both_files() {
    let dir = scratch("no-minimal");
    fs::write(dir.join("vmlinuz"), "kernel").unwrap();
    assert!(read_minimal(&dir).is_err());
    fs::write(dir.join("initramfs.img"), "").unwrap();
    assert!(read_minimal(&dir).is_err());
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn the_minimal_child_can_come_from_where_it_goes() {
    let dir = scratch("minimal");
    fs::write(dir.join("vmlinuz"), "kernel").unwrap();
    fs::write(dir.join("initramfs.img"), "initramfs").unwrap();
    fs::write(dir.join("stale"), "").unwrap();
    let files = read_minimal(&dir).unwrap();
    publish_minimal(&dir, &files).unwrap();
    assert_eq!(fs::read_to_string(dir.join("vmlinuz")).unwrap(), "kernel");
    assert_eq!(
        fs::read_to_string(dir.join("initramfs.img")).unwrap(),
        "initramfs"
    );
    assert!(!dir.join("stale").exists());
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn an_lsblk_profile_hides_loop_devices_until_its_override_reads_their_partitions() {
    let dir = scratch("apparmor");
    assert!(!hides_loop_devices(&dir));
    fs::write(dir.join("lsblk"), "profile lsblk /usr/bin/lsblk {}\n").unwrap();
    assert!(hides_loop_devices(&dir));
    fs::create_dir(dir.join("local")).unwrap();
    let local = |rules: &str| {
        fs::write(dir.join("local").join("lsblk"), rules).unwrap();
        hides_loop_devices(&dir)
    };
    for hiding in [
        "# Site-specific additions\n",
        "# /dev/loop@{int} rk,\n# /dev/loop@{int}p@{int} rk,\n",
        "/dev/loop-control rw,\n/dev/loop@{int} rk,\n",
        "deny /dev/loop* r,\n",
    ] {
        assert!(local(hiding), "{hiding:?}");
    }
    for reading in [
        "/dev/loop@{int} rk,\n/dev/loop@{int}p@{int} rk,\n",
        "owner /dev/loop* r, # every loop device\n",
    ] {
        assert!(!local(reading), "{reading:?}");
    }
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn the_checkout_name_is_the_directory_and_a_digest_of_its_path() {
    // printf '/src/Azl Images_2' | sha256sum
    assert_eq!(
        checkout(Path::new("/src/Azl Images_2")),
        "azl-images-2-bdd91928"
    );
}

#[test]
fn only_one_command_holds_the_checkout_lock() {
    let root = scratch("lock");
    let held = lock(&root).unwrap();
    assert!(lock(&root).is_err());
    drop(held);
    assert!(lock(&root).is_ok());
    fs::remove_dir_all(&root).unwrap();
}

#[test]
fn a_submodules_head_comes_from_its_status_line() {
    let head = "1ac547f93e96dffc2285972662d2ad2cb1da2f4b";
    let status =
        |state: char| format!("{state}{head} third_party/openvmm (remotes/origin/hv/main)\n");
    assert_eq!(submodule_head(&status(' ')), Some(head));
    // Checked out, at another commit than the superproject records.
    assert_eq!(submodule_head(&status('+')), Some(head));
    assert_eq!(submodule_head(&status('-')), None);
    assert_eq!(submodule_head(""), None);
    assert_eq!(submodule_head(" 1ac547f9 third_party/openvmm\n"), None);
}
