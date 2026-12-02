//! `cargo xtask verify`: Verus verification, one `cargo verus` run per verified crate
//! (`[package.metadata.verus] verify = true`), as docs/verification.md prescribes.

use std::env::{self, consts::EXE_SUFFIX};
use std::ffi::OsString;
use std::iter;

use anyhow::{Context, Result, bail};

use crate::workspace::Workspace;
use crate::{process, tools, trust};

/// The target that verified crates are verified and linted for: hv's.
pub const TARGET: &str = "x86_64-unknown-none";

/// The environment variable behind `--threads`'s default, so that runs on a shared machine can
/// leave CPUs to each other.
const THREADS_VAR: &str = "HV_VERUS_THREADS";

#[derive(clap::Args)]
pub struct Args {
    /// Verify only this crate
    #[arg(long = "crate", value_name = "CRATE")]
    krate: Option<String>,
    /// Verify only this module and its submodules, without the crate's dependencies
    #[arg(long, value_name = "MODULE", requires = "krate")]
    verify_module: Option<String>,
    /// Verify only this function of the module (not its submodules)
    #[arg(long, value_name = "FUNCTION", requires = "verify_module")]
    verify_function: Option<String>,
    /// Don't verify the crates' dependencies (cargo verus focus)
    #[arg(long)]
    focus: bool,
    /// SMT resource limit per query, instead of each crate's `[package.metadata.hv] rlimit`
    #[arg(long)]
    rlimit: Option<u64>,
    /// Solver threads per crate (Verus --num-threads), instead of $HV_VERUS_THREADS. Without
    /// either, Verus uses one per CPU
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u32).range(1..))]
    threads: Option<u32>,
    /// More options for Verus, after `--`: for example `-- -V spinoff-all`
    #[arg(last = true, value_name = "VERUS_OPTIONS")]
    verus_options: Vec<String>,
}

pub fn run(workspace: &Workspace, args: &Args) -> Result<()> {
    let selected = |name: &String| args.krate.as_ref().is_none_or(|krate| krate == name);
    let crates: Vec<_> = workspace
        .packages
        .iter()
        .filter(|package| package.verified && selected(&package.name))
        .collect();
    if crates.is_empty() {
        if let Some(krate) = &args.krate {
            bail!("{krate} isn't a verified crate ([package.metadata.verus] verify = true)");
        }
        println!("no verified crates");
        return Ok(());
    }
    let verus = tools::dir(workspace, "verus", Some("verus-x86-win"))?;
    let z3 = verus.join(format!("z3{EXE_SUFFIX}"));
    let path = env::var_os("PATH").unwrap_or_default();
    let path = env::join_paths(iter::once(verus).chain(env::split_paths(&path)))?;
    // Verifying one module or function needs focus mode.
    let focus = args.focus || args.verify_module.is_some();
    let threads = threads(args.threads, env::var_os(THREADS_VAR))?.map(|n| n.to_string());
    let mut commands = Vec::new();
    for package in crates {
        let mut cargo = workspace.cargo();
        // Unset, the verus driver sets VERUS_Z3_PATH for its children only, and then cargo
        // re-verifies everything on every run.
        cargo.env("PATH", &path).env("VERUS_Z3_PATH", &z3);
        cargo.args([
            "verus",
            if focus { "focus" } else { "verify" },
            "--package",
            &package.name,
        ]);
        cargo.args([
            "--check-toolchain",
            "--fwd-verus-args-to",
            "roots",
            "--target",
            TARGET,
        ]);
        cargo.args(["--", "--expand-errors"]);
        if let Some(rlimit) = args.rlimit.or(package.rlimit) {
            cargo.args(["--rlimit", &rlimit.to_string()]);
        }
        if let Some(threads) = &threads {
            cargo.args(["--num-threads", threads]);
        }
        // A crate that trusts nothing must keep it that way. Verus refuses partial verification
        // with --no-cheating.
        if args.verify_module.is_none() && trust::findings(workspace, package)?.is_empty() {
            cargo.arg("--no-cheating");
        }
        match (&args.verify_module, &args.verify_function) {
            (Some(module), Some(function)) => cargo.args([
                "--verify-only-module",
                module,
                "--verify-function",
                function,
            ]),
            (Some(module), None) => cargo.args(["--verify-module", module]),
            (None, _) => &mut cargo,
        };
        cargo.args(&args.verus_options);
        commands.push(cargo);
    }
    process::run_all(commands)
}

/// Verus's thread count: `flag` (`--threads`), else `var` ($HV_VERUS_THREADS) unless it's empty,
/// else none, which leaves Verus's default.
fn threads(flag: Option<u32>, var: Option<OsString>) -> Result<Option<u32>> {
    match (flag, var) {
        (Some(threads), _) => Ok(Some(threads)),
        (None, Some(var)) if !var.is_empty() => {
            let threads = var.to_str().and_then(|var| var.parse::<u32>().ok());
            let threads = threads.filter(|&threads| threads > 0);
            let message = || format!("{THREADS_VAR} must be a positive integer, not {var:?}");
            threads.map(Some).with_context(message)
        }
        _ => Ok(None),
    }
}

#[cfg(test)]
mod tests;
