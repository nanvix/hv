//! `cargo xtask lint`: rustfmt, and clippy for every package on its own target.

use anyhow::Result;

use crate::process;
use crate::workspace::Workspace;

pub fn run(workspace: &Workspace) -> Result<()> {
    let mut fmt = workspace.cargo();
    fmt.args(["fmt", "--all", "--check"]);
    let mut host = workspace.cargo_host("clippy");
    host.args(["--all-targets", "--", "-D", "warnings"]);
    let mut checks = vec![fmt, host];
    for (package, target) in workspace.bare_metal() {
        let mut clippy = workspace.cargo();
        clippy.args(["clippy", "--package", &package.name, "--target", target]);
        clippy.args(["--", "-D", "warnings"]);
        checks.push(clippy);
    }
    process::run_all(checks)
}
