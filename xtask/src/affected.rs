// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `--affected <base>`: the packages that the changes since `<base>` can affect, so that a pull
//! request's CI builds, tests, lints, and verifies only those (docs/ci.md).

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

use anyhow::Result;

use crate::workspace::{Package, Workspace};
use crate::{fuzz, process};

/// The inputs that every package shares: the workspace's manifest and lock, the toolchain, the
/// pinned tools, cargo's and the formatters' configuration, xtask, and CI. A change to one of them
/// affects every package. An entry ending in `/` is a directory.
const SHARED: [&str; 9] = [
    "Cargo.lock",
    "Cargo.toml",
    "rust-toolchain.toml",
    "tools/versions.toml",
    "rustfmt.toml",
    "clippy.toml",
    ".cargo/",
    ".github/",
    "xtask/",
];

/// The packages that the changes since `base` can affect: every package that holds a changed
/// file, and every package that depends on one, directly or not. A change can't affect any other
/// package. `None` means every package: a shared input changed, or git couldn't diff against
/// `base`.
pub fn affected(workspace: &Workspace, base: &str) -> Option<BTreeSet<String>> {
    let files = match changed(&workspace.root, base) {
        Ok(files) => files,
        Err(error) => {
            eprintln!("note: checking every package: {error:#}");
            return None;
        }
    };
    let packages = packages(&workspace.root, &workspace.packages, &files);
    match &packages {
        None => eprintln!("note: checking every package, because a shared input changed"),
        Some(packages) if packages.is_empty() => eprintln!("note: no package is affected"),
        Some(packages) => {
            let names: Vec<_> = packages.iter().map(String::as_str).collect();
            eprintln!("note: checking the affected packages: {}", names.join(", "));
        }
    }
    packages
}

/// The files that differ between the merge base of `base` and HEAD, and the working tree, plus the
/// untracked ones: paths from the repository root. Renames count as both of their paths.
fn changed(root: &Path, base: &str) -> Result<Vec<String>> {
    let git = |args: &[&str]| -> Result<String> {
        let output = process::stdout(Command::new("git").current_dir(root).args(args))?;
        Ok(String::from_utf8(output)?)
    };
    let merge_base = git(&["merge-base", base, "HEAD"])?;
    let merge_base = merge_base.trim();
    // NUL-separated (-z), so that git doesn't quote paths with unusual characters.
    let diff = git(&["diff", "--name-only", "--no-renames", "-z", merge_base])?;
    let untracked = git(&["ls-files", "--others", "--exclude-standard", "-z"])?;
    Ok((diff.split('\0').chain(untracked.split('\0')))
        .filter(|file| !file.is_empty())
        .map(str::to_owned)
        .collect())
}

/// The packages in `workspace` (rooted at `root`) that changes to `files` can affect, or `None` if
/// one of them is a shared input.
fn packages(root: &Path, workspace: &[Package], files: &[String]) -> Option<BTreeSet<String>> {
    let shared = |file: &str| {
        (SHARED.iter()).any(|&shared| {
            if shared.ends_with('/') {
                file.starts_with(shared)
            } else {
                file == shared
            }
        })
    };
    if files.iter().any(|file| shared(file)) {
        return None;
    }
    // Each file belongs to the package whose directory holds it most closely, if any: the others,
    // such as docs/, belong to no package.
    let owner = |file: &String| {
        let path = root.join(file);
        (workspace.iter())
            .filter(|package| path.starts_with(&package.dir))
            .max_by_key(|package| package.dir.components().count())
            .map(|package| package.name.clone())
    };
    let mut affected: BTreeSet<_> = files.iter().filter_map(owner).collect();
    // fuzz/ is a workspace of its own, which lint and test check while a change in it affects it,
    // as `fuzz::PACKAGE`, or while one of the packages that it depends on is affected.
    if files.iter().any(|file| file.starts_with("fuzz/")) {
        affected.insert(fuzz::PACKAGE.to_owned());
    }
    // The scenarios' manifests are in no package's directory, but xtask's tests load them.
    let manifest = |file: &String| file.starts_with("tests/scenarios/") && file.ends_with(".toml");
    if files.iter().any(manifest) {
        affected.insert(env!("CARGO_PKG_NAME").to_owned());
    }
    loop {
        let dependents: Vec<_> = (workspace.iter())
            .filter(|package| !affected.contains(&package.name))
            .filter(|package| package.dependencies.iter().any(|d| affected.contains(d)))
            .map(|package| package.name.clone())
            .collect();
        if dependents.is_empty() {
            return Some(affected);
        }
        affected.extend(dependents);
    }
}

#[cfg(test)]
mod tests;
