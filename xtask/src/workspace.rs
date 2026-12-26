//! The cargo workspace: its root and its member packages.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, ensure};
use serde_json::Value;

use crate::process;

/// The target that the verified crates are verified and linted for: hv's.
pub const VERIFIED_TARGET: &str = "x86_64-unknown-none";

pub struct Workspace {
    pub root: PathBuf,
    pub packages: Vec<Package>,
    /// The packages that the commands work on: every one, unless `--affected` narrowed them.
    scope: Option<BTreeSet<String>>,
}

/// A workspace member.
pub struct Package {
    pub name: String,
    pub dir: PathBuf,
    /// The only target the package builds for (`[package.metadata.hv] target`); `None` for
    /// host packages.
    pub target: Option<String>,
    /// The only host OS that the package builds on (`[package.metadata.hv] os`), such as
    /// `"linux"` for the root partition's tools; `None` for any.
    pub os: Option<String>,
    /// Whether Verus verifies the package (`[package.metadata.verus] verify = true`).
    pub verified: bool,
    /// The package's Verus resource limit per query (`[package.metadata.hv] rlimit`).
    pub rlimit: Option<u64>,
    /// The functions that `cargo xtask verify --margins` lets take more than 80% of the budget,
    /// each with the issue that brings it back under (`[package.metadata.hv] above-margin`).
    pub above_margin: BTreeMap<String, u64>,
    /// For a bare-metal package, the sets of cargo features, each a comma-separated list, that
    /// `cargo xtask lint` also lints it with, beside its default features
    /// (`[package.metadata.hv] lint-features`).
    pub lint_features: Vec<String>,
    /// Whether the package uses VerusSync (`verus_state_machines_macros`), whose state machines
    /// expand to the `assume`s and `external_body` items that Verus's `--no-cheating` rejects.
    pub verus_sync: bool,
    /// The workspace packages that it depends on, of any kind (path dependencies).
    pub dependencies: Vec<String>,
    /// The packages that it builds on, as cargo resolves them, after any `[patch]` or `[replace]`:
    /// those of its normal and build dependencies, not its dev-dependencies, which only its tests
    /// use. Each comes with where it comes from. Empty until [`Workspace::resolve`].
    pub builds_on: Vec<(String, Origin)>,
    /// Whether it's a procedural macro crate.
    pub proc_macro: bool,
    /// The root files of its library and binaries, whose modules hold what it compiles outside its
    /// tests, examples, and build script.
    pub roots: Vec<PathBuf>,
}

/// Where a dependency comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    /// The workspace.
    Member,
    /// crates.io, with everything that it builds on.
    CratesIo,
    /// Anywhere else: another path, a git repository, or another registry, for it or for something
    /// that it builds on.
    Other,
}

/// How `cargo metadata` names crates.io as a dependency's source.
const CRATES_IO: [&str; 2] = [
    "registry+https://github.com/rust-lang/crates.io-index",
    "sparse+https://index.crates.io/",
];

/// The kinds of the targets whose code a package compiles for its users: its library, in any of
/// its forms, and its binaries.
const CRATE_KINDS: [&str; 7] = [
    "lib",
    "rlib",
    "dylib",
    "cdylib",
    "staticlib",
    "proc-macro",
    "bin",
];

impl Workspace {
    pub fn load() -> Result<Self> {
        let xtask = Path::new(env!("CARGO_MANIFEST_DIR"));
        let root = xtask.parent().expect("xtask is a workspace member");
        let mut workspace = Self {
            root: root.to_path_buf(),
            packages: Vec::new(),
            scope: None,
        };
        let metadata = ["metadata", "--format-version=1", "--no-deps"];
        workspace.packages = parse_packages(&process::stdout(workspace.cargo().args(metadata))?)?;
        Ok(workspace)
    }

    /// Limits `build`, `test`, `lint`, and `verify` to `packages`, or lifts the limit with `None`.
    pub fn limit(&mut self, packages: Option<BTreeSet<String>>) {
        self.scope = packages;
    }

    /// Fills in what each package builds on ([`Package::builds_on`]) from cargo's resolution of the
    /// workspace with all its features.
    pub fn resolve(&mut self) -> Result<()> {
        let metadata = ["metadata", "--format-version=1", "--all-features"];
        let json = process::stdout(self.cargo().args(metadata))?;
        parse_builds_on(&mut self.packages, &json)
    }

    /// Whether the commands work on `package`: always, unless [`Workspace::limit`] excluded it.
    pub fn in_scope(&self, package: &Package) -> bool {
        self.in_scope_name(&package.name)
    }

    /// Whether the commands work on what `name` names: a package, or fuzz/ (`fuzz::PACKAGE`).
    pub fn in_scope_name(&self, name: &str) -> bool {
        (self.scope.as_ref()).is_none_or(|scope| scope.contains(name))
    }

    /// Whether the commands work on everything: no [`Workspace::limit`], or a shared input, such
    /// as `.github/`, changed.
    pub fn checks_everything(&self) -> bool {
        self.scope.is_none()
    }

    /// A `cargo` command that runs in the workspace root.
    pub fn cargo(&self) -> Command {
        // `cargo xtask` runs xtask with CARGO set to its own cargo.
        let mut command = Command::new(env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
        command.current_dir(&self.root);
        command
    }

    /// `cargo <subcommand>` for every package in scope except the bare-metal ones and those for
    /// another host OS, or `None` if there's no such package.
    pub fn cargo_host(&self, subcommand: &str) -> Option<Command> {
        let mut command = self.cargo();
        command.arg(subcommand);
        let other_os: Vec<_> = (self.packages.iter())
            .filter(|package| !package.builds_here() && self.in_scope(package))
            .map(|package| package.name.as_str())
            .collect();
        if !other_os.is_empty() {
            let names = other_os.join(", ");
            eprintln!("note: skipping the packages for another OS: {names}");
        }
        if self.scope.is_none() {
            command.arg("--workspace");
            for package in self
                .packages
                .iter()
                .filter(|package| package.target.is_some() || !package.builds_here())
            {
                command.args(["--exclude", &package.name]);
            }
            return Some(command);
        }
        let host = (self.packages.iter()).filter(|package| {
            package.target.is_none() && package.builds_here() && self.in_scope(package)
        });
        let mut any = false;
        for package in host {
            command.args(["--package", &package.name]);
            any = true;
        }
        any.then_some(command)
    }

    /// The bare-metal packages in scope, each with its target.
    pub fn bare_metal(&self) -> impl Iterator<Item = (&Package, &str)> {
        self.packages
            .iter()
            .filter(|package| self.in_scope(package))
            .filter_map(|package| Some((package, package.target.as_deref()?)))
    }
}

impl Package {
    /// Whether the package builds on this host's OS.
    pub fn builds_here(&self) -> bool {
        (self.os.as_deref()).is_none_or(|os| os == env::consts::OS)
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
        os: package["metadata"]["hv"]["os"].as_str().map(str::to_owned),
        verified: package["metadata"]["verus"]["verify"] == true,
        rlimit: package["metadata"]["hv"]["rlimit"].as_u64(),
        above_margin: (package["metadata"]["hv"]["above-margin"]
            .as_object()
            .into_iter())
        .flatten()
        .filter_map(|(function, issue)| Some((function.clone(), issue.as_u64()?)))
        .collect(),
        lint_features: lint_features(&package["metadata"]["hv"]),
        verus_sync: (package["dependencies"].as_array().into_iter().flatten())
            .any(|dependency| dependency["name"] == "verus_state_machines_macros"),
        dependencies: Vec::new(),
        builds_on: Vec::new(),
        proc_macro: (package["targets"].as_array().into_iter().flatten())
            .flat_map(|target| target["kind"].as_array().into_iter().flatten())
            .any(|kind| kind == "proc-macro"),
        roots: (package["targets"].as_array().into_iter().flatten())
            .filter(|target| {
                (target["kind"].as_array().into_iter().flatten())
                    .any(|kind| CRATE_KINDS.contains(&kind.as_str().unwrap_or_default()))
            })
            .filter_map(|target| target["src_path"].as_str().map(PathBuf::from))
            .collect(),
    };
    let mut members: Vec<_> = packages.iter().map(package).collect();
    // A dependency on a member is a path dependency whose path is the member's directory.
    let dirs: Vec<_> = (members.iter())
        .map(|member| (member.dir.clone(), member.name.clone()))
        .collect();
    let member = |dependency: &Value| {
        let path = Path::new(dependency["path"].as_str()?);
        dirs.iter()
            .find(|(dir, _)| dir == path)
            .map(|(_, name)| name)
    };
    for (member_package, package) in members.iter_mut().zip(packages) {
        let dependencies = package["dependencies"].as_array().into_iter().flatten();
        member_package.dependencies = dependencies.filter_map(member).cloned().collect();
    }
    Ok(members)
}

/// The feature sets in a package's `[package.metadata.hv]` table, `hv`, that `cargo xtask lint` also
/// lints it with (`lint-features`).
fn lint_features(hv: &Value) -> Vec<String> {
    (hv["lint-features"].as_array().into_iter().flatten())
        .filter_map(|features| features.as_str().map(str::to_owned))
        .collect()
}

/// Fills in what each of `packages`, the workspace's, builds on from `json`, `cargo metadata`'s
/// output with its resolve graph. That graph names the package that cargo builds for each
/// dependency, which a `[patch]` or `[replace]` may have swapped for another: a `vstd` from a path
/// is no longer crates.io's, and nor is a `vstd` that builds on a crate from a path.
fn parse_builds_on(packages: &mut [Package], json: &[u8]) -> Result<()> {
    let metadata: Value = serde_json::from_slice(json).context("failed to parse cargo metadata")?;
    let members: BTreeSet<_> = (metadata["workspace_members"]
        .as_array()
        .into_iter()
        .flatten())
    .filter_map(Value::as_str)
    .collect();
    // Each package's name and source, by ID.
    let known: BTreeMap<_, _> = (metadata["packages"].as_array().into_iter().flatten())
        .filter_map(|package| {
            let name = package["name"].as_str()?;
            Some((package["id"].as_str()?, (name, package["source"].as_str())))
        })
        .collect();
    let nodes = metadata["resolve"]["nodes"]
        .as_array()
        .context("cargo metadata has no resolve graph")?;
    // A node's normal and build dependencies, not its dev-dependencies, which only tests use.
    let builds = |node: &'_ Value| -> Vec<String> {
        (node["deps"].as_array().into_iter().flatten())
            .filter(|dependency| {
                (dependency["dep_kinds"].as_array().into_iter().flatten())
                    .any(|kind| kind["kind"] != "dev")
            })
            .map(|dependency| dependency["pkg"].as_str().unwrap_or_default().to_owned())
            .collect()
    };
    let graph: BTreeMap<_, _> = (nodes.iter())
        .map(|node| (node["id"].as_str().unwrap_or_default(), builds(node)))
        .collect();
    // Whether the package `id`, and everything that it builds on, comes from crates.io.
    let from_crates_io = |id: &str| {
        let (mut stack, mut seen) = (vec![id.to_owned()], BTreeSet::new());
        while let Some(id) = stack.pop() {
            if !seen.insert(id.clone()) {
                continue;
            }
            let source = known.get(id.as_str()).and_then(|(_, source)| *source);
            if !source.is_some_and(|source| CRATES_IO.contains(&source)) {
                return false;
            }
            stack.extend(graph.get(id.as_str()).into_iter().flatten().cloned());
        }
        true
    };
    let mut resolved = BTreeSet::new();
    for node in nodes {
        let id = node["id"].as_str().unwrap_or_default();
        if !members.contains(id) {
            continue;
        }
        let (name, _) = known
            .get(id)
            .context("cargo metadata lacks a member's package")?;
        let Some(package) = packages.iter_mut().find(|package| package.name == *name) else {
            continue;
        };
        let mut builds_on = Vec::new();
        for id in builds(node) {
            let (name, _) = known
                .get(id.as_str())
                .with_context(|| format!("cargo metadata lacks the package {id}"))?;
            let origin = if members.contains(id.as_str()) {
                Origin::Member
            } else if from_crates_io(&id) {
                Origin::CratesIo
            } else {
                Origin::Other
            };
            builds_on.push(((*name).to_owned(), origin));
        }
        package.builds_on = builds_on;
        resolved.insert(package.name.clone());
    }
    for package in packages.iter() {
        ensure!(
            resolved.contains(&package.name),
            "cargo metadata doesn't resolve the package {}",
            package.name
        );
    }
    Ok(())
}

/// The Rust source files under `dir`, except build outputs, sorted.
pub fn rust_files(dir: &Path) -> Result<Vec<PathBuf>> {
    files(dir, &["rs"])
}

/// The files under `dir` with one of `extensions`, except build outputs, sorted.
pub fn files(dir: &Path, extensions: &[&str]) -> Result<Vec<PathBuf>> {
    let mut found = Vec::new();
    let entries = fs::read_dir(dir).with_context(|| format!("failed to read {}", dir.display()))?;
    for entry in entries {
        let path = entry?.path();
        if path.is_dir() && !path.ends_with("target") {
            found.extend(files(&path, extensions)?);
        } else if (path.extension())
            .is_some_and(|extension| extensions.iter().any(|e| extension == *e))
        {
            found.push(path);
        }
    }
    found.sort();
    Ok(found)
}

#[cfg(test)]
mod tests;
