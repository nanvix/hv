// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hvctl manages hv's child partitions (docs/hvctl.md). Each partition has a manifest in
//! `/etc/hv/partitions`, and the systemd service `hv-partition@<name>` supervises its VMM, which
//! `hvctl exec` starts.

mod manifest;
mod vmm;

use std::io;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::{Command, ExitCode};

use anyhow::{Context, Result};
use clap::{Parser, Subcommand};

use crate::manifest::Manifest;

/// Manages hv's child partitions.
#[derive(Parser)]
#[command(version)]
struct Cli {
    #[command(subcommand)]
    command: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Replace hvctl with the partition's VMM, as hv-partition@<NAME>.service does
    Exec { name: String },
}

fn main() -> ExitCode {
    match run(Cli::parse()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("hvctl: {error:#}");
            ExitCode::FAILURE
        }
    }
}

fn run(cli: Cli) -> Result<()> {
    match cli.command {
        Cmd::Exec { name } => exec(&name),
    }
}

/// Replaces hvctl with the partition's VMM, on the partition's CPUs.
fn exec(name: &str) -> Result<()> {
    let manifest = Manifest::load(Path::new(manifest::DIR), name)?;
    if let Some(cpus) = manifest.vp_cpus()? {
        pin(&cpus)?;
    }
    let (program, args) = vmm::command(&manifest);
    let error = Command::new(program).args(args).exec();
    Err(error).with_context(|| format!("failed to run {program}"))
}

/// Pins the calling thread to `cpus`, and so the VMM that replaces hvctl, and its threads.
fn pin(cpus: &[usize]) -> Result<()> {
    // SAFETY: Zeros are an empty CPU set.
    let mut set: libc::cpu_set_t = unsafe { std::mem::zeroed() };
    for &cpu in cpus {
        // SAFETY: `cpu` is below CPU_SETSIZE, as the manifest's check makes sure.
        unsafe { libc::CPU_SET(cpu, &mut set) };
    }
    // SAFETY: `set` is a CPU set of its size, and 0 names the calling thread.
    let result = unsafe { libc::sched_setaffinity(0, size_of::<libc::cpu_set_t>(), &set) };
    if result != 0 {
        return Err(io::Error::last_os_error()).context("failed to pin the VMM to vp_cpus");
    }
    Ok(())
}
