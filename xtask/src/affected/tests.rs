// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::collections::BTreeSet;
use std::path::Path;

use super::packages;
use crate::workspace::Package;

/// A workspace in /ws: hv depends on hv-spec, which depends on hv-abi, and hv-test dev-depends on
/// hv; hv-acpi stands alone.
fn workspace() -> Vec<Package> {
    let package = |name: &str, dir: &str, dependencies: &[&str]| Package {
        name: name.to_owned(),
        dir: Path::new("/ws").join(dir),
        target: None,
        os: None,
        verified: false,
        rlimit: None,
        above_margin: Default::default(),
        lint_features: Vec::new(),
        verus_sync: false,
        dependencies: dependencies.iter().map(|&d| d.to_owned()).collect(),
        builds_on: Vec::new(),
        proc_macro: false,
        roots: Vec::new(),
    };
    vec![
        package("hv-abi", "crates/hv-abi", &[]),
        package("hv-spec", "crates/hv-spec", &["hv-abi"]),
        package("hv", "hv", &["hv-spec"]),
        package("hv-test", "tests/hv-test", &["hv"]),
        package("hv-acpi", "crates/hv-acpi", &[]),
    ]
}

fn affected(files: &[&str]) -> Option<Vec<String>> {
    let files: Vec<_> = files.iter().map(|&file| file.to_owned()).collect();
    packages(Path::new("/ws"), &workspace(), &files).map(|set| set.into_iter().collect())
}

fn names(names: &[&str]) -> Option<Vec<String>> {
    let names: BTreeSet<_> = names.iter().map(|&name| name.to_owned()).collect();
    Some(names.into_iter().collect())
}

#[test]
fn a_change_affects_its_package_and_every_dependent() {
    let abi = affected(&["crates/hv-abi/src/boot.rs"]);
    assert_eq!(abi, names(&["hv", "hv-abi", "hv-spec", "hv-test"]));
    assert_eq!(affected(&["hv/linker.ld"]), names(&["hv", "hv-test"]));
    assert_eq!(
        affected(&["crates/hv-acpi/Cargo.toml"]),
        names(&["hv-acpi"])
    );
}

#[test]
fn files_outside_every_package_affect_none() {
    assert_eq!(affected(&["docs/ci.md", "README.md"]), names(&[]));
    assert_eq!(affected(&[]), names(&[]));
}

#[test]
fn a_change_in_fuzz_affects_the_fuzz_targets_alone() {
    let fuzz = affected(&["fuzz/src/lib.rs", "fuzz/corpus/hypercalls/lifecycle"]);
    assert_eq!(fuzz, names(&["fuzz"]));
    assert_eq!(
        affected(&["fuzz/Cargo.toml", "crates/hv-acpi/src/lib.rs"]),
        names(&["fuzz", "hv-acpi"])
    );
}

#[test]
fn a_scenarios_manifest_affects_xtask_alone() {
    let manifest = affected(&["tests/scenarios/root-smoke.toml", "docs/testing.md"]);
    assert_eq!(manifest, names(&["xtask"]));
    let driver = affected(&["tests/scenarios/child-linux/driver.sh"]);
    assert_eq!(driver, names(&[]));
}

#[test]
fn a_shared_input_affects_everything() {
    for shared in [
        "Cargo.lock",
        "Cargo.toml",
        "rust-toolchain.toml",
        "tools/versions.toml",
        ".github/workflows/ci.yml",
        "xtask/src/main.rs",
    ] {
        assert_eq!(affected(&["docs/ci.md", shared]), None, "{shared}");
    }
    // Only the workspace's own manifest is shared.
    assert_eq!(
        affected(&["crates/hv-abi/Cargo.toml"]).map(|p| p.len()),
        Some(4)
    );
}
