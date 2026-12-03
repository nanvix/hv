//! `cargo xtask lint`: rustfmt, clippy for every package on its own target (and verified crates on
//! hv's), verusfmt for the verified crates, and rustfmt and clippy for fuzz/.

use std::env::consts::EXE_SUFFIX;
use std::process::Command;

use anyhow::Result;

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
        let mut clippy = workspace.cargo();
        clippy.args(["clippy", "--package", &package.name, "--target", target]);
        clippy.args(["--", "-D", "warnings"]);
        checks.push(clippy);
    }
    let verified: Vec<_> = (workspace.packages.iter())
        .filter(|package| package.verified && workspace.in_scope(package))
        .collect();
    if !verified.is_empty() {
        let verusfmt =
            tools::dir(workspace, "verusfmt", None)?.join(format!("verusfmt{EXE_SUFFIX}"));
        for package in verified {
            let mut clippy = workspace.cargo();
            clippy.args([
                "clippy",
                "--package",
                &package.name,
                "--target",
                VERIFIED_TARGET,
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
    fuzz::finish(process::run_all(checks), stale)
}
