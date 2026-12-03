// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::env;
use std::fs;
use std::path::{self, Path, PathBuf};
use std::process;
use std::time::SystemTime;

use super::{artifacts, dependencies, flags, in_container, targets};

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
        bad = ["corpus"]
        "#,
    )
    .unwrap();
    assert_eq!(
        flags(&manifest, "walker").unwrap(),
        ["-max_len=1024", "-len_control=0"]
    );
    assert!(flags(&manifest, "hypercalls").unwrap().is_empty());
    assert!(flags(&toml::Table::new(), "walker").unwrap().is_empty());
    assert!(flags(&manifest, "bad").is_err());
}

#[test]
fn fuzz_gives_flags_only_to_its_targets() {
    let manifest = repository_toml("fuzz/Cargo.toml");
    let known = targets(&manifest).unwrap();
    let metadata = &manifest["package"]["metadata"];
    for target in metadata
        .get("flags")
        .into_iter()
        .flat_map(|f| f.as_table().unwrap().keys())
    {
        assert!(
            known.contains(target),
            "{target} has flags but isn't a target"
        );
        flags(&manifest, target).unwrap();
    }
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
        "minimized-crash-01",
        "notes.txt",
    ] {
        fs::write(dir.join(file), "").unwrap();
    }
    let found = artifacts(&dir, SystemTime::UNIX_EPOCH).unwrap();
    assert_eq!(
        found,
        ["crash-01", "leak-02", "timeout-03"].map(|file| dir.join(file))
    );
    assert!(
        artifacts(&dir.join("missing"), SystemTime::UNIX_EPOCH)
            .unwrap()
            .is_empty()
    );
    fs::remove_dir_all(&dir).unwrap();
}
