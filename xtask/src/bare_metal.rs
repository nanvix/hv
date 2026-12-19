// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `cargo xtask bare-metal`: the host side of the unattended runs on the bare-metal test machine
//! (docs/bare-metal.md, "Unattended runs").

mod bundle;
mod hvlog;
mod machine;
mod predict;
mod replay;
mod report;
mod scrub;
mod stops;
pub mod unpack;
mod watchdog;

use std::path::{Path, PathBuf};

use anyhow::Result;
use clap::{Args as ClapArgs, Subcommand};

use crate::workspace::Workspace;

#[derive(ClapArgs)]
pub struct Args {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Turn a run's bundle into report.md and facts.json, with identifying details scrubbed
    Report {
        /// The bundle: the run's directory, which holds plan.toml, state.json, and boot/, or
        /// <run>.tar.gz, which is checked against the <run>.sha256 beside it and unpacked under
        /// target/bare-metal/_bundles/
        bundle: PathBuf,
        /// Where the report goes (default: target/bare-metal/<run>/)
        #[arg(long)]
        out: Option<PathBuf>,
    },
}

pub fn run(workspace: &Workspace, args: &Args) -> Result<()> {
    match &args.command {
        Command::Report { bundle, out } => {
            let dir = if bundle.is_file() {
                let name = bundle.file_name().unwrap_or_default().to_string_lossy();
                let stem = name.strip_suffix(".tar.gz").unwrap_or(&name);
                // A run's name, which can't climb out of `_bundles`, or be all of it.
                hv_bm::check_name("bundle", stem)?;
                let target = workspace.root.join("target").join("bare-metal");
                // Not a run's name, so that no report's directory is it.
                unpack::unpack(
                    bundle,
                    &target.join("_bundles").join(stem),
                    unpack::MAX_BYTES,
                )?
            } else {
                bundle.clone()
            };
            let bundle = bundle::Bundle::load(&dir)?;
            let out = out.clone().unwrap_or_else(|| {
                workspace
                    .root
                    .join("target")
                    .join("bare-metal")
                    .join(&bundle.run)
            });
            report::write(&bundle, &out)?;
            println!("{}", out.join("report.md").display());
            Ok(())
        }
    }
}

/// Writes the report of the unpacked bundle in `dir` to `out`, as `cargo xtask bare-metal report`
/// does, and returns the problems that reading it found: the files that are missing or don't
/// parse.
pub fn report(dir: &Path, out: &Path) -> Result<Vec<String>> {
    let bundle = bundle::Bundle::load(dir)?;
    report::write(&bundle, out)?;
    Ok(bundle.problems)
}
