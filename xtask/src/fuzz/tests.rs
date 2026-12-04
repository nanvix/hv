// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{self, Path, PathBuf};
use std::process;

use anyhow::anyhow;

use super::{artifacts, dependencies, finish, flags, in_container, refuses_update, seeds, targets};

/// The repository's file at `path`, parsed.
fn repository_toml(path: &str) -> toml::Table {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join(path);
    toml::from_str(&fs::read_to_string(path).unwrap()).unwrap()
}

#[test]
fn the_fuzz_toolchain_is_the_pinned_nightly() {
    let toolchain = repository_toml("fuzz/rust-toolchain.toml");
    let versions = repository_toml("tools/versions.toml");
    assert_eq!(
        toolchain["toolchain"]["channel"],
        versions["fuzz"]["nightly"]
    );
}

#[test]
fn the_fuzz_targets_build_the_workspace_vstd() {
    let fuzz = repository_toml("fuzz/Cargo.toml");
    let workspace = repository_toml("Cargo.toml");
    if let Some(vstd) = fuzz["dependencies"].get("vstd") {
        let pinned = &workspace["workspace"]["dependencies"]["vstd"]["version"];
        assert_eq!(&vstd["version"], pinned);
    }
}

#[test]
fn the_targets_are_the_binaries() {
    let manifest: toml::Table = toml::from_str(
        r#"
        [[bin]]
        name = "hypercalls"
        path = "fuzz_targets/hypercalls.rs"

        [[bin]]
        name = "walker"
        path = "fuzz_targets/walker.rs"
        "#,
    )
    .unwrap();
    assert_eq!(targets(&manifest).unwrap(), ["hypercalls", "walker"]);
    assert!(targets(&toml::Table::new()).unwrap().is_empty());
}

#[test]
fn a_targets_flags_are_its_metadata() {
    let manifest: toml::Table = toml::from_str(
        r#"
        [package.metadata.flags]
        walker = ["-max_len=1024", "-len_control=0"]
        slow = ["-timeout=30", "-rss_limit_mb=4096"]
        bad = ["corpus"]
        timed = ["-max_total_time=5"]
        elsewhere = ["-artifact_prefix=/tmp/"]
        once = ["-runs=1"]
        dashes = ["--"]
        "#,
    )
    .unwrap();
    assert_eq!(
        flags(&manifest, "walker").unwrap(),
        ["-max_len=1024", "-len_control=0"]
    );
    assert_eq!(
        flags(&manifest, "slow").unwrap(),
        ["-timeout=30", "-rss_limit_mb=4096"]
    );
    assert!(flags(&manifest, "hypercalls").unwrap().is_empty());
    assert!(flags(&toml::Table::new(), "walker").unwrap().is_empty());
    for refused in ["bad", "timed", "elsewhere", "once", "dashes"] {
        assert!(flags(&manifest, refused).is_err(), "{refused}");
    }
}

#[test]
fn fuzz_gives_flags_and_seeds_only_to_its_targets() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let manifest = repository_toml("fuzz/Cargo.toml");
    let known = targets(&manifest).unwrap();
    let metadata = &manifest["package"]["metadata"];
    for key in ["flags", "seeds"] {
        let lists = metadata.get(key).into_iter();
        for target in lists.flat_map(|lists| lists.as_table().unwrap().keys()) {
            assert!(
                known.contains(target),
                "{target} has {key} but isn't a target"
            );
            if key == "flags" {
                flags(&manifest, target).unwrap();
            } else {
                let found = seeds(&root, &manifest, target).unwrap();
                assert!(!found.is_empty(), "{target}'s seeds match no file");
            }
        }
    }
}

#[test]
fn a_targets_seeds_are_the_files_that_its_patterns_match() {
    let root: PathBuf = env::temp_dir().join(format!("hv-xtask-fuzz-seeds-{}", process::id()));
    let _ = fs::remove_dir_all(&root);
    for file in [
        "fixtures/q35/APIC.dat",
        "fixtures/q35/FACP.dat",
        "fixtures/numa/APIC.dat",
    ] {
        fs::create_dir_all(root.join(file).parent().unwrap()).unwrap();
        fs::write(root.join(file), "").unwrap();
    }
    fs::write(root.join("fixtures/README.md"), "").unwrap();
    let manifest: toml::Table = toml::from_str(
        r#"
        [package.metadata.seeds]
        madt = ["fixtures/*/APIC.dat", "fixtures/q35/APIC.dat"]
        none = ["fixtures/*/SRAT.dat", "elsewhere/*"]
        up = ["fixtures/../secret"]
        drive = ["C:/fixtures/*/APIC.dat"]
        backslash = ["fixtures\\q35/APIC.dat"]
        "#,
    )
    .unwrap();
    assert_eq!(
        seeds(&root, &manifest, "madt").unwrap(),
        ["fixtures/numa/APIC.dat", "fixtures/q35/APIC.dat"]
    );
    assert!(seeds(&root, &manifest, "none").unwrap().is_empty());
    assert!(seeds(&root, &manifest, "walker").unwrap().is_empty());
    for refused in ["up", "drive", "backslash"] {
        assert!(seeds(&root, &manifest, refused).is_err(), "{refused}");
    }
    fs::remove_dir_all(&root).unwrap();
}

#[test]
fn the_fuzzed_packages_are_the_path_dependencies() {
    let manifest: toml::Table = toml::from_str(
        r#"
        [dependencies]
        arbitrary = "=1.5.0"
        hv-mm = { path = "../crates/hv-mm" }
        paging = { path = "../crates/hv-paging", package = "hv-paging" }
        vstd = { version = "=0.0.0", default-features = false }
        "#,
    )
    .unwrap();
    assert_eq!(dependencies(&manifest), ["hv-mm", "hv-paging"]);
}

#[test]
fn only_an_artifact_under_target_images_maps_into_the_container() {
    let images = path::absolute("target/images").unwrap();
    let crash = images.join("fuzz").join("hypercalls").join("crash-0a1b");
    assert_eq!(
        in_container(&images, &crash).unwrap(),
        "/out/fuzz/hypercalls/crash-0a1b"
    );
    assert!(in_container(&images, Path::new("crash-0a1b")).is_err());
}

#[test]
fn the_artifacts_are_the_inputs_that_libfuzzer_saved() {
    let dir: PathBuf = env::temp_dir().join(format!("hv-xtask-fuzz-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    for file in [
        "crash-01",
        "leak-02",
        "timeout-03",
        "slow-unit-04",
        "minimized-crash-01",
        "notes.txt",
    ] {
        fs::write(dir.join(file), "").unwrap();
    }
    let found = artifacts(&dir).unwrap();
    assert_eq!(
        found,
        BTreeSet::from(["crash-01", "leak-02", "timeout-03"].map(|file| dir.join(file)))
    );
    assert!(artifacts(&dir.join("missing")).unwrap().is_empty());
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn only_a_lock_that_cargo_may_not_write_is_stale() {
    // The pinned cargo's words, then older ones'.
    assert!(refuses_update(
        "error: cannot update the lock file /src/fuzz/Cargo.lock because --locked was passed to \
         prevent this\nhelp: to generate the lock file without accessing the network, remove the \
         --locked flag and use --offline instead."
    ));
    assert!(refuses_update(
        "error: the lock file /src/fuzz/Cargo.lock needs to be updated but --locked was passed to \
         prevent this"
    ));
    assert!(!refuses_update(
        "error: failed to get `arbitrary` as a dependency of package `hv-fuzz v0.0.0 (/src/fuzz)`"
    ));
    assert!(!refuses_update(
        "error: failed to parse manifest at `/src/fuzz/Cargo.toml`"
    ));
}

#[test]
fn a_stale_lock_fails_after_the_other_checks_with_their_failure_as_its_cause() {
    let stale = || Some("fuzz/Cargo.lock is out of date".to_owned());
    assert!(finish(Ok(()), None).is_ok());
    let alone = finish(Ok(()), stale()).unwrap_err();
    assert_eq!(format!("{alone:#}"), "fuzz/Cargo.lock is out of date");
    let both = finish(Err(anyhow!("1 of 3 checks failed")), stale()).unwrap_err();
    assert_eq!(
        format!("{both:#}"),
        "fuzz/Cargo.lock is out of date: 1 of 3 checks failed"
    );
    let failed = finish(Err(anyhow!("1 of 3 checks failed")), None).unwrap_err();
    assert_eq!(format!("{failed:#}"), "1 of 3 checks failed");
}
