// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `cargo xtask fuzz`: builds a fuzz target from fuzz/ with cargo-fuzz and runs it in the build
//! container (`docker/scripts/fuzz.sh`), on every host, or minimizes a crash that it found
//! (docs/architecture/build-and-test.md, "Fuzzing"). fuzz/ is a workspace of its own, which
//! `cargo xtask lint` and `test` also check, with the root's toolchain, when it or a crate that it
//! fuzzes changes.

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use anyhow::{Context, Result, anyhow, bail, ensure};
use clap::Args as ClapArgs;

use crate::workspace::Workspace;
use crate::{docker, process};

/// The name that `--affected` gives fuzz/ when a file in it changes: it's no workspace package.
pub const PACKAGE: &str = "fuzz";

/// The cargo command that brings fuzz/Cargo.lock up to date after a crate that fuzz/ builds
/// changed its dependencies: it refreshes the entries of the repository's crates, and keeps every
/// other version.
const UPDATE_LOCK: [&str; 4] = [
    "update",
    "--workspace",
    "--manifest-path",
    "fuzz/Cargo.toml",
];

#[derive(ClapArgs)]
pub struct Args {
    /// The target to run: one of `--list`'s
    #[arg(required_unless_present = "list")]
    target: Option<String>,
    /// List the targets, fuzz/fuzz_targets/<target>.rs
    #[arg(long, conflicts_with_all = ["target", "time", "tmin"])]
    list: bool,
    /// How long to fuzz, or to minimize with --tmin, in seconds (at least 1: libFuzzer takes 0 as no
    /// limit)
    #[arg(long, default_value_t = 60, value_parser = clap::value_parser!(u64).range(1..))]
    time: u64,
    /// Minimize this crash, which a run left in target/images/fuzz/<target>/, instead of fuzzing
    #[arg(long, value_name = "ARTIFACT")]
    tmin: Option<PathBuf>,
}

pub fn run(workspace: &Workspace, args: &Args) -> Result<()> {
    let manifest = manifest(&workspace.root)?;
    let targets = targets(&manifest)?;
    if args.list {
        for target in targets {
            println!("{target}");
        }
        return Ok(());
    }
    let target = args.target.as_deref().unwrap_or_default();
    ensure!(
        targets.iter().any(|known| known == target),
        "fuzz/ has no target {target}: `cargo xtask fuzz --list` lists them"
    );
    let images = workspace.root.join("target").join("images");
    let time = args.time.to_string();
    let flags = flags(&manifest, target)?;
    // The container builds fuzz/ from a checkout that it can't write to. Outside CI, the lock is
    // brought up to date here, as cargo does in `cargo xtask lint` and `test`.
    if stale(workspace)? {
        let why = "the container builds fuzz/ from a read-only checkout";
        ensure!(!ci(), stale_message(why));
        let mut update = workspace.cargo();
        update.args(UPDATE_LOCK);
        process::run(&mut update)?;
    }
    if let Some(artifact) = &args.tmin {
        let artifact = in_container(&images, artifact)?;
        let mut script = vec!["tmin", target, &artifact, &time];
        script.extend(flags.iter().map(String::as_str));
        return docker::run(workspace, "fuzz", &script);
    }
    // The inputs that this run adds are the failing ones: libFuzzer names an input after its
    // contents, and the container's clock may not match the host's.
    let dir = images.join("fuzz").join(target);
    let before = artifacts(&dir)?;
    // fuzz.sh takes the target's flags, then, after a `--`, its seeds from elsewhere.
    let seeds = seeds(&workspace.root, &manifest, target)?;
    let mut script = vec!["run", target, time.as_str()];
    script.extend(flags.iter().map(String::as_str));
    script.push("--");
    script.extend(seeds.iter().map(String::as_str));
    let result = docker::run(workspace, "fuzz", &script);
    if result.is_err() {
        for artifact in artifacts(&dir)?.difference(&before) {
            eprintln!(
                "note: {} holds an input that fails: `cargo xtask fuzz {target} --tmin {}` \
                 minimizes it",
                artifact.display(),
                artifact.display()
            );
        }
    }
    result
}

/// The commands that `cargo xtask lint` adds for fuzz/, if it's in scope: rustfmt, and clippy
/// without libFuzzer, so that the root's toolchain checks the targets and compiles no C++.
pub fn lint(workspace: &Workspace) -> Result<Vec<Command>> {
    if !in_scope(workspace)? {
        return Ok(Vec::new());
    }
    let mut fmt = workspace.cargo();
    fmt.args(["fmt", "--manifest-path", "fuzz/Cargo.toml", "--check"]);
    let mut clippy = cargo(workspace, "clippy");
    clippy.args([
        "--no-default-features",
        "--all-targets",
        "--",
        "-D",
        "warnings",
    ]);
    Ok(vec![fmt, clippy])
}

/// The command that `cargo xtask test` adds for fuzz/'s own tests, if it's in scope.
pub fn test(workspace: &Workspace) -> Result<Option<Command>> {
    if !in_scope(workspace)? {
        return Ok(None);
    }
    let mut test = cargo(workspace, "test");
    test.arg("--no-default-features");
    Ok(Some(test))
}

/// Why `cargo xtask lint` and `test` leave out fuzz/'s commands, if fuzz/ is in scope and its lock
/// is out of date in CI. They run their other commands, then fail with it ([`finish`]), so that
/// the lock hides none of their results.
pub fn stale_lock(workspace: &Workspace) -> Result<Option<String>> {
    if !ci() || !in_scope(workspace)? {
        return Ok(None);
    }
    Ok(stale(workspace)?.then(|| stale_message("CI checks fuzz/ with --locked")))
}

/// `result`, or, if fuzz/'s lock was out of date, a failure that says so ([`stale_lock`]), with
/// `result`'s failure as its cause.
pub fn finish(result: Result<()>, stale: Option<String>) -> Result<()> {
    match (result, stale) {
        (result, None) => result,
        (Ok(()), Some(stale)) => Err(anyhow!(stale)),
        (Err(error), Some(stale)) => Err(error.context(stale)),
    }
}

/// Whether fuzz/Cargo.lock is out of date: cargo would have to update it. Any other failure, such
/// as a network or manifest error, isn't this one, and fuzz/'s own commands report it.
fn stale(workspace: &Workspace) -> Result<bool> {
    let mut metadata = workspace.cargo();
    metadata.args(["metadata", "--locked", "--format-version", "1"]);
    metadata.args(["--manifest-path", "fuzz/Cargo.toml"]);
    let output = (metadata.stdout(Stdio::null()).stderr(Stdio::piped()))
        .output()
        .context("failed to start `cargo metadata` on fuzz/")?;
    Ok(!output.status.success() && refuses_update(&String::from_utf8_lossy(&output.stderr)))
}

/// Whether cargo's errors say that --locked kept it from writing a lock file: "cannot update the
/// lock file … because --locked was passed", as the pinned cargo says, or "… needs to be updated
/// but --locked was passed", as older ones do.
fn refuses_update(stderr: &str) -> bool {
    stderr.contains("--locked was passed")
}

fn stale_message(why: &str) -> String {
    format!(
        "fuzz/Cargo.lock is out of date with the crates that fuzz/ builds (a dependency changed), \
         and {why}: run `cargo {}`, and commit fuzz/Cargo.lock",
        UPDATE_LOCK.join(" ")
    )
}

/// Whether xtask runs in CI, where fuzz/Cargo.lock must be up to date.
fn ci() -> bool {
    env::var_os("CI").is_some()
}

/// `cargo <subcommand>` on fuzz/ with the root's toolchain, which builds in target/fuzz: under the
/// root's target directory, which CI's cache keeps. In CI, fuzz/Cargo.lock must be up to date, as
/// the container's read-only checkout needs it to be. Elsewhere, cargo updates it, as it does the
/// root's lock, when a crate that fuzz/ depends on changes its dependencies.
fn cargo(workspace: &Workspace, subcommand: &str) -> Command {
    let mut cargo = workspace.cargo();
    cargo.args([subcommand, "--manifest-path", "fuzz/Cargo.toml"]);
    if ci() {
        cargo.arg("--locked");
    }
    cargo.args(["--target-dir", "target/fuzz"]);
    cargo
}

/// Whether the commands work on fuzz/: when they work on every package, when a file in fuzz/
/// changed, or when one of the workspace packages that it depends on is in scope.
fn in_scope(workspace: &Workspace) -> Result<bool> {
    if !workspace.root.join("fuzz").join("Cargo.toml").is_file() {
        return Ok(false);
    }
    if workspace.in_scope_name(PACKAGE) {
        return Ok(true);
    }
    let manifest = manifest(&workspace.root)?;
    Ok(dependencies(&manifest)
        .iter()
        .any(|name| workspace.in_scope_name(name)))
}

/// fuzz/Cargo.toml, parsed.
fn manifest(root: &Path) -> Result<toml::Table> {
    let path = root.join("fuzz").join("Cargo.toml");
    let text =
        fs::read_to_string(&path).with_context(|| format!("failed to read {}", path.display()))?;
    toml::from_str(&text).with_context(|| format!("failed to parse {}", path.display()))
}

/// The fuzz targets: the binaries that `manifest` declares.
fn targets(manifest: &toml::Table) -> Result<Vec<String>> {
    let Some(bins) = manifest.get("bin") else {
        return Ok(Vec::new());
    };
    let bins = bins
        .as_array()
        .context("fuzz/Cargo.toml's [[bin]] isn't an array")?;
    bins.iter()
        .map(|bin| {
            let name = bin.get("name").and_then(toml::Value::as_str);
            name.map(str::to_owned)
                .context("a [[bin]] in fuzz/Cargo.toml has no name")
        })
        .collect()
}

/// The libFuzzer flags that `manifest` adds to `target`'s runs and minimizations:
/// `[package.metadata.flags]`. They come after fuzz.sh's own, and libFuzzer takes a repeated flag's
/// last value, so the flags that fuzz.sh sets for the mode, the time, and where inputs go are
/// refused.
fn flags(manifest: &toml::Table, target: &str) -> Result<Vec<String>> {
    const RUNNERS: [&str; 6] = [
        "-max_total_time",
        "-artifact_prefix",
        "-exact_artifact_path",
        "-runs",
        "-merge",
        "-minimize_crash",
    ];
    let flags = listed(manifest, "flags", target)?;
    for flag in &flags {
        ensure!(
            !flag.starts_with("--"),
            "fuzz/Cargo.toml's flags for {target} hold {flag}, which fuzz.sh would take for the end \
             of the flags"
        );
        let name = flag.split('=').next().unwrap_or_default();
        ensure!(
            !RUNNERS.contains(&name),
            "fuzz/Cargo.toml's flags for {target} hold {flag}, which fuzz.sh sets"
        );
        ensure!(
            flag.starts_with('-'),
            "fuzz/Cargo.toml's flags for {target} hold {flag}, which isn't a flag"
        );
    }
    Ok(flags)
}

/// The seeds that `manifest` gives `target` from elsewhere in the repository at `root`:
/// `[package.metadata.seeds]`, paths from the root in which a `*` component matches any name. The
/// files that they match, as paths from the root with `/`s.
fn seeds(root: &Path, manifest: &toml::Table, target: &str) -> Result<Vec<String>> {
    let mut found = BTreeSet::new();
    for pattern in listed(manifest, "seeds", target)? {
        let mut paths = vec![String::new()];
        for part in pattern.split('/') {
            // A `\` or a `:` could make a Windows path that `Path::join` doesn't put under the root.
            ensure!(
                !matches!(part, "" | "." | "..") && !part.contains(['\\', ':']),
                "fuzz/Cargo.toml's seeds for {target} hold {pattern}, which isn't a path from the \
                 repository's root"
            );
            let mut next = Vec::new();
            for path in &paths {
                let join = |name: &str| match path.as_str() {
                    "" => name.to_owned(),
                    path => format!("{path}/{name}"),
                };
                if part != "*" {
                    next.push(join(part));
                    continue;
                }
                let Ok(entries) = fs::read_dir(root.join(path)) else {
                    continue;
                };
                for entry in entries {
                    next.push(join(&entry?.file_name().to_string_lossy()));
                }
            }
            paths = next;
        }
        found.extend(paths.into_iter().filter(|path| root.join(path).is_file()));
    }
    Ok(found.into_iter().collect())
}

/// The strings that `manifest`'s `[package.metadata.<key>]` lists for `target`, if any.
fn listed(manifest: &toml::Table, key: &str, target: &str) -> Result<Vec<String>> {
    let package = manifest.get("package");
    let metadata = package.and_then(|package| package.get("metadata"));
    let lists = metadata.and_then(|metadata| metadata.get(key));
    let Some(list) = lists.and_then(|lists| lists.get(target)) else {
        return Ok(Vec::new());
    };
    let list = (list.as_array())
        .with_context(|| format!("fuzz/Cargo.toml's {key} for {target} aren't an array"))?;
    list.iter()
        .map(|item| {
            let item = item.as_str();
            let item = item
                .with_context(|| format!("fuzz/Cargo.toml's {key} for {target} hold a non-string"));
            item.map(str::to_owned)
        })
        .collect()
}

/// The packages that `manifest` depends on by path: the workspace packages that its targets fuzz.
fn dependencies(manifest: &toml::Table) -> Vec<String> {
    let table = manifest.get("dependencies").and_then(toml::Value::as_table);
    (table.into_iter().flatten())
        .filter(|(_, dependency)| dependency.get("path").is_some())
        .map(|(key, dependency)| {
            let package = dependency.get("package").and_then(toml::Value::as_str);
            package.unwrap_or(key).to_owned()
        })
        .collect()
}

/// Where the container sees `artifact`, a file under `images` (target/images), which it mounts at
/// `/out`.
fn in_container(images: &Path, artifact: &Path) -> Result<String> {
    let absolute = std::path::absolute(artifact)
        .with_context(|| format!("failed to make {} absolute", artifact.display()))?;
    let Ok(relative) = absolute.strip_prefix(images) else {
        bail!(
            "{} isn't under {}, which the container sees: copy it there",
            artifact.display(),
            images.display()
        );
    };
    let parts: Vec<_> = (relative.components())
        .map(|part| part.as_os_str().to_string_lossy().into_owned())
        .collect();
    Ok(format!("/out/{}", parts.join("/")))
}

/// The failing inputs that libFuzzer left in `dir`: crashes, leaks, timeouts, and out-of-memory
/// inputs. Its slow units don't fail a run.
fn artifacts(dir: &Path) -> Result<BTreeSet<PathBuf>> {
    const KINDS: [&str; 4] = ["crash-", "leak-", "timeout-", "oom-"];
    let Ok(entries) = fs::read_dir(dir) else {
        return Ok(BTreeSet::new());
    };
    let mut found = BTreeSet::new();
    for entry in entries {
        let entry = entry?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if KINDS.iter().any(|kind| name.starts_with(kind)) {
            found.insert(entry.path());
        }
    }
    Ok(found)
}

#[cfg(test)]
mod tests;
