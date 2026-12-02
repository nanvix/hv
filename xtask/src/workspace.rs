//! The cargo workspace: its root and its member packages.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result};
use serde_json::Value;

use crate::process;

/// The target that the verified crates are verified and linted for: hv's.
pub const VERIFIED_TARGET: &str = "x86_64-unknown-none";

pub struct Workspace {
    pub root: PathBuf,
    pub packages: Vec<Package>,
}

/// A workspace member.
pub struct Package {
    pub name: String,
    pub dir: PathBuf,
    /// The only target the package builds for (`[package.metadata.hv] target`); `None` for
    /// host packages.
    pub target: Option<String>,
    /// Whether Verus verifies the package (`[package.metadata.verus] verify = true`).
    pub verified: bool,
    /// The package's Verus resource limit per query (`[package.metadata.hv] rlimit`).
    pub rlimit: Option<u64>,
    /// Whether the package uses VerusSync (`verus_state_machines_macros`), whose state machines
    /// expand to the `assume`s and `external_body` items that Verus's `--no-cheating` rejects.
    pub verus_sync: bool,
}

impl Workspace {
    pub fn load() -> Result<Self> {
        let xtask = Path::new(env!("CARGO_MANIFEST_DIR"));
        let root = xtask.parent().expect("xtask is a workspace member");
        let mut workspace = Self {
            root: root.to_path_buf(),
            packages: Vec::new(),
        };
        let metadata = ["metadata", "--format-version=1", "--no-deps"];
        workspace.packages = parse_packages(&process::stdout(workspace.cargo().args(metadata))?)?;
        Ok(workspace)
    }

    /// A `cargo` command that runs in the workspace root.
    pub fn cargo(&self) -> Command {
        // `cargo xtask` runs xtask with CARGO set to its own cargo.
        let mut command = Command::new(env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
        command.current_dir(&self.root);
        command
    }

    /// `cargo <subcommand>` for every package except the bare-metal ones.
    pub fn cargo_host(&self, subcommand: &str) -> Command {
        let mut command = self.cargo();
        command.args([subcommand, "--workspace"]);
        for (package, _) in self.bare_metal() {
            command.args(["--exclude", &package.name]);
        }
        command
    }

    /// The bare-metal packages, each with its target.
    pub fn bare_metal(&self) -> impl Iterator<Item = (&Package, &str)> {
        self.packages
            .iter()
            .filter_map(|package| Some((package, package.target.as_deref()?)))
    }
}

/// Parses the packages out of `cargo metadata` output.
fn parse_packages(json: &[u8]) -> Result<Vec<Package>> {
    let metadata: Value = serde_json::from_slice(json).context("failed to parse cargo metadata")?;
    let packages = metadata["packages"]
        .as_array()
        .context("cargo metadata lists no packages")?;
    let package = |package: &Value| Package {
        name: package["name"].as_str().unwrap_or_default().to_owned(),
        dir: Path::new(package["manifest_path"].as_str().unwrap_or_default())
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_default(),
        target: package["metadata"]["hv"]["target"]
            .as_str()
            .map(str::to_owned),
        verified: package["metadata"]["verus"]["verify"] == true,
        rlimit: package["metadata"]["hv"]["rlimit"].as_u64(),
        verus_sync: (package["dependencies"].as_array().into_iter().flatten())
            .any(|dependency| dependency["name"] == "verus_state_machines_macros"),
    };
    Ok(packages.iter().map(package).collect())
}

/// The Rust source files under `dir`, except build outputs, sorted.
pub fn rust_files(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut files = Vec::new();
    let entries = fs::read_dir(dir).with_context(|| format!("failed to read {}", dir.display()))?;
    for entry in entries {
        let path = entry?.path();
        if path.is_dir() && !path.ends_with("target") {
            files.extend(rust_files(&path)?);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            files.push(path);
        }
    }
    files.sort();
    Ok(files)
}

#[cfg(test)]
mod tests;
