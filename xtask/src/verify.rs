//! `cargo xtask verify`: Verus verification, one `cargo verus` run per verified crate
//! (`[package.metadata.verus] verify = true`).

use std::env;
use std::iter;

use anyhow::{Result, bail};

use crate::workspace::Workspace;
use crate::{process, tools};

#[derive(clap::Args)]
pub struct Args {
    /// Verify only this crate
    #[arg(long = "crate", value_name = "CRATE")]
    krate: Option<String>,
    /// Verify only this module and its submodules (Verus --verify-module)
    #[arg(long, value_name = "MODULE", requires = "krate")]
    verify_module: Option<String>,
    /// Don't verify the crate's dependencies (cargo verus focus)
    #[arg(long)]
    focus: bool,
    /// SMT resource limit per query, roughly in seconds (Verus --rlimit; docs/PLAN.md section 6.5)
    #[arg(long, default_value_t = 60)]
    rlimit: u32,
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
    let path = env::var_os("PATH").unwrap_or_default();
    let path = env::join_paths(iter::once(verus).chain(env::split_paths(&path)))?;
    let mode = if args.focus { "focus" } else { "verify" };
    let rlimit = args.rlimit.to_string();
    let commands = crates.iter().map(|package| {
        let mut cargo = workspace.cargo();
        cargo.env("PATH", &path);
        cargo.args(["verus", mode, "--package", &package.name]);
        cargo.args(["--", "--expand-errors", "--rlimit", &rlimit]);
        if let Some(module) = &args.verify_module {
            cargo.args(["--verify-module", module]);
        }
        cargo.args(&args.verus_options);
        cargo
    });
    process::run_all(commands.collect())
}
