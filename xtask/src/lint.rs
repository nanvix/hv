//! `cargo xtask lint`: rustfmt, clippy for every package on its own target (and verified crates on
//! hv's, with all their features), with the feature sets that a package's `lint-features` adds,
//! verusfmt for the verified crates, rustfmt and clippy for fuzz/, and actionlint for the workflows.

use std::env::consts::EXE_SUFFIX;
use std::fs::{self, File};
use std::process::Command;

use anyhow::{Context, Result};

use crate::workspace::{self, VERIFIED_TARGET, Workspace};
use crate::{fuzz, process, tools};

pub fn run(workspace: &Workspace) -> Result<()> {
    let mut fmt = workspace.cargo();
    fmt.args(["fmt", "--all", "--check"]);
    let mut checks = vec![fmt];
    if let Some(mut host) = workspace.cargo_host("clippy") {
        host.args(["--all-targets", "--", "-D", "warnings"]);
        checks.push(host);
    }
    for (package, target) in workspace.bare_metal() {
        let extra = package.lint_features.iter().map(Some);
        for features in [None].into_iter().chain(extra) {
            let mut clippy = workspace.cargo();
            clippy.args(["clippy", "--package", &package.name, "--target", target]);
            if let Some(features) = features {
                clippy.args(["--features", features.as_str()]);
            }
            clippy.args(["--", "-D", "warnings"]);
            checks.push(clippy);
        }
    }
    let verified: Vec<_> = (workspace.packages.iter())
        .filter(|package| package.verified && workspace.in_scope(package))
        .collect();
    if !verified.is_empty() {
        let verusfmt =
            tools::dir(workspace, "verusfmt", None)?.join(format!("verusfmt{EXE_SUFFIX}"));
        for package in verified {
            // Every feature, as `cargo xtask verify` has them: the code that one gates is linted.
            let mut clippy = workspace.cargo();
            clippy.args([
                "clippy",
                "--package",
                &package.name,
                "--target",
                VERIFIED_TARGET,
                "--all-features",
            ]);
            clippy.args(["--", "-D", "warnings"]);
            let mut check = Command::new(&verusfmt);
            // rustfmt checks the code outside verus! {}.
            check.args(["--check", "--verus-only"]);
            check.args(workspace::rust_files(&package.dir)?);
            checks.extend([clippy, check]);
        }
    }
    // A stale fuzz/Cargo.lock leaves fuzz/'s checks out, and fails the lint after the others.
    let stale = fuzz::stale_lock(workspace)?;
    if stale.is_none() {
        checks.extend(fuzz::lint(workspace)?);
    }
    checks.extend(actionlint(workspace)?);
    fuzz::finish(process::run_all(checks), stale)
}

/// actionlint on each workflow in .github/workflows/, when the lint covers everything, as it does
/// whenever .github/ changes. The workflows name their local actions `$/.github/actions/<name>`,
/// which actionlint doesn't know, so it reads each workflow from its standard input with `$/` as
/// `./`. That keeps every line and column, and lets actionlint check the local actions' inputs and
/// outputs. Its shellcheck and pyflakes passes stay off, since neither tool is pinned.
fn actionlint(workspace: &Workspace) -> Result<Vec<Command>> {
    if !workspace.checks_everything() {
        return Ok(Vec::new());
    }
    let actionlint =
        tools::dir(workspace, "actionlint", None)?.join(format!("actionlint{EXE_SUFFIX}"));
    let workflows = workspace.root.join(".github").join("workflows");
    let mut names = Vec::new();
    let entries = fs::read_dir(&workflows)
        .with_context(|| format!("failed to read {}", workflows.display()))?;
    for entry in entries {
        let name = entry?.file_name().to_string_lossy().into_owned();
        if name.ends_with(".yml") || name.ends_with(".yaml") {
            names.push(name);
        }
    }
    names.sort();
    let staged = workspace.root.join("target").join("actionlint");
    fs::create_dir_all(&staged)
        .with_context(|| format!("failed to create {}", staged.display()))?;
    let mut checks = Vec::new();
    for name in names {
        let path = workflows.join(&name);
        let workflow = fs::read_to_string(&path)
            .with_context(|| format!("failed to read {}", path.display()))?;
        let copy = staged.join(&name);
        fs::write(&copy, local_actions(&workflow))
            .with_context(|| format!("failed to write {}", copy.display()))?;
        let input =
            File::open(&copy).with_context(|| format!("failed to open {}", copy.display()))?;
        let mut check = Command::new(&actionlint);
        check.current_dir(&workspace.root).stdin(input);
        check.args(["-shellcheck=", "-pyflakes=", "-stdin-filename"]);
        check.args([format!(".github/workflows/{name}"), "-".to_owned()]);
        checks.push(check);
    }
    Ok(checks)
}

/// `workflow` with each local action, `uses: $/<path>`, named `./<path>`: as long, so that every
/// line and column stays where it is.
fn local_actions(workflow: &str) -> String {
    let mut local = String::with_capacity(workflow.len());
    for line in workflow.split_inclusive('\n') {
        let rest = line.trim_start();
        let rest = rest.strip_prefix('-').map_or(rest, str::trim_start);
        let value = (rest.strip_prefix("uses:").map(str::trim_start))
            .map(|value| value.strip_prefix(['"', '\'']).unwrap_or(value));
        match value.and_then(|value| value.strip_prefix("$/")) {
            Some(path) => {
                local.push_str(&line[..line.len() - path.len() - 2]);
                local.push_str("./");
                local.push_str(path);
            }
            None => local.push_str(line),
        }
    }
    local
}

#[cfg(test)]
mod tests;
