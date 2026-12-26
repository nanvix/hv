//! `cargo xtask verify`: Verus verification, one `cargo verus focus` run per verified crate
//! (`[package.metadata.verus] verify = true`), as docs/verification.md prescribes.

mod margins;
pub mod table;

use std::env::{self, consts::EXE_SUFFIX};
use std::ffi::OsString;
use std::iter;
use std::path::PathBuf;

use anyhow::{Context, Result, ensure};

use crate::workspace::{VERIFIED_TARGET, Workspace};
use crate::{process, tools, trust};

/// The environment variable behind `--threads`'s default, so that runs on a shared machine can
/// leave CPUs to each other.
const THREADS_VAR: &str = "HV_VERUS_THREADS";

/// Verus's `--rlimit` without the option: a crate without a budget's.
const VERUS_RLIMIT: u64 = 10;

#[derive(clap::Args)]
pub struct Args {
    /// Verify only this crate; more than one `--crate` verifies each of them
    #[arg(long = "crate", value_name = "CRATE")]
    crates: Vec<String>,
    /// Verify only this module and its submodules
    #[arg(long, value_name = "MODULE", requires = "crates")]
    verify_module: Option<String>,
    /// Verify only this function of the module (not its submodules)
    #[arg(long, value_name = "FUNCTION", requires = "verify_module")]
    verify_function: Option<String>,
    /// SMT resource limit per query, instead of each crate's `[package.metadata.hv] rlimit`
    #[arg(long)]
    rlimit: Option<u64>,
    /// Solver threads per crate (Verus --num-threads), instead of $HV_VERUS_THREADS. Without
    /// either, Verus uses one per CPU
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u32).range(1..))]
    threads: Option<u32>,
    /// Report each function's largest query as a share of its crate's budget: list those above
    /// 70%, and fail for one above 80% unless its crate's `above-margin` names it
    #[arg(long)]
    margins: bool,
    /// Also write every function's share to this file, for `cargo xtask margins`
    #[arg(long, value_name = "FILE", requires = "margins")]
    save: Option<PathBuf>,
    /// More options for Verus, after `--`: for example `-- -V spinoff-all`
    #[arg(last = true, value_name = "VERUS_OPTIONS")]
    verus_options: Vec<String>,
}

pub fn run(workspace: &Workspace, args: &Args) -> Result<()> {
    let requested: Vec<_> = (workspace.packages.iter())
        .filter(|package| package.verified)
        .filter(|package| args.crates.is_empty() || args.crates.contains(&package.name))
        .collect();
    for krate in &args.crates {
        ensure!(
            requested.iter().any(|package| package.name == *krate),
            "{krate} isn't a verified crate ([package.metadata.verus] verify = true)"
        );
    }
    // A crate that `--affected` leaves out has nothing to verify, even if `--crate` names it.
    let crates: Vec<_> = (requested.into_iter())
        .filter(|package| workspace.in_scope(package))
        .collect();
    if crates.is_empty() {
        println!("no verified crates to verify");
        return Ok(());
    }
    let verus = tools::dir(workspace, "verus", Some("verus-x86-win"))?;
    let z3 = verus.join(format!("z3{EXE_SUFFIX}"));
    ensure!(
        z3.is_file(),
        "z3 isn't in {}: install Verus with tools/setup-windows.ps1, or set HV_VERUS_DIR",
        verus.display()
    );
    let path = env::var_os("PATH").unwrap_or_default();
    let path = env::join_paths(iter::once(verus).chain(env::split_paths(&path)))?;
    let threads = threads(args.threads, env::var_os(THREADS_VAR))?;
    let mut commands = Vec::new();
    for package in crates {
        // A crate that trusts nothing, in its sources or in the macros of the workspace packages
        // that it builds on, must keep it that way, unless it uses VerusSync, whose generated code
        // fails --no-cheating.
        let no_cheating = !package.verus_sync
            && trust::findings(workspace, package)?.is_empty()
            && trust::borrowed(workspace, package)?.is_empty();
        let mut cargo = workspace.cargo();
        // Unset, the verus driver sets VERUS_Z3_PATH for its children only, and then cargo
        // re-verifies everything on every run.
        cargo.env("PATH", &path).env("VERUS_Z3_PATH", &z3);
        // focus verifies this crate alone, with these options: it builds the dependencies without
        // verifying them, and each verified one has its own run, under its own budget. Every
        // feature of the crate's is on, so that the code that a feature gates, a test hook's
        // among it, is verified too.
        cargo.args([
            "verus",
            "focus",
            "--package",
            &package.name,
            "--all-features",
        ]);
        cargo.args(["--check-toolchain", "--target", VERIFIED_TARGET, "--"]);
        cargo.args(verus_args(args, package.rlimit, threads, no_cheating));
        let budget = args.rlimit.or(package.rlimit).unwrap_or(VERUS_RLIMIT);
        commands.push((package, budget, cargo));
    }
    if args.margins {
        let logs = workspace.root.join("target").join("margins");
        let options = args.verus_options.join(" ");
        let whole = args.verify_module.is_none();
        return margins::run(commands, &logs, &options, whole, args.save.as_deref());
    }
    process::run_all(commands.into_iter().map(|(_, _, cargo)| cargo).collect())
}

/// The Verus options of one crate's run, given the crate's budget (`rlimit`) and whether it can
/// take `--no-cheating`.
fn verus_args(
    args: &Args,
    rlimit: Option<u64>,
    threads: Option<u32>,
    no_cheating: bool,
) -> Vec<String> {
    let mut verus = vec!["--expand-errors".to_owned()];
    if let Some(rlimit) = args.rlimit.or(rlimit) {
        verus.extend(["--rlimit".to_owned(), rlimit.to_string()]);
    }
    if let Some(threads) = threads {
        verus.extend(["--num-threads".to_owned(), threads.to_string()]);
    }
    // Verus refuses --no-cheating with partial verification.
    if let Some(module) = &args.verify_module {
        let only = match &args.verify_function {
            Some(function) => vec![
                "--verify-only-module",
                module.as_str(),
                "--verify-function",
                function.as_str(),
            ],
            None => vec!["--verify-module", module.as_str()],
        };
        verus.extend(only.into_iter().map(str::to_owned));
    } else if no_cheating {
        verus.push("--no-cheating".to_owned());
    }
    verus.extend(args.verus_options.iter().cloned());
    verus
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
