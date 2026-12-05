// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-bm-probe records a machine for hv's bare-metal ladder, from the ladder's native Linux boot,
//! without hv: what hv's boot checks read, so that an agent can tell from the records alone why hv
//! refuses the machine, or that it shouldn't. It only reads: it never writes an MSR, PCI
//! configuration space, or MMIO. It runs as root, with Linux's `msr` module loaded.
//!
//! Each collector writes its records under `--out`, every file whole or not at all:
//! - `cpuid/cpu<N>.txt`: logical CPU N's CPUID leaves and subleaves;
//! - `cpu.json`: each CPU's identity, and what hv's choice of mitigations reads;
//! - `vmx.json`: each CPU's IA32_FEATURE_CONTROL and VMX capability MSRs;
//! - `firmware.json`: the firmware's vendor, version, and date, Secure Boot, and the TPM;
//! - `acpi/<table>.bin` and `acpi.json`: every ACPI table that Linux lists, raw, what hv's checks
//!   read of them, and the RSDP, the XSDT, and the RSDT from the ACPI regions, with hv's verdicts;
//! - `predict.json` and `predict.txt`: hv's refusal checks in hv's order, each predicted where the
//!   probe can run hv's own check on what it reads, with the line that hv would log;
//! - `summary.json`: each collector's outcome.

mod acpi;
mod cpu;
mod devices;
mod dmar;
mod firmware;
mod locks;
mod out;
mod predict;
mod sys;
#[cfg(test)]
mod testing;
#[cfg(test)]
mod tests;
mod vmx;
mod watchdog;

use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::Result;
use clap::Parser;
use serde::Serialize;

use crate::out::Out;
use crate::sys::{Cpu, Native};

/// Records the machine for hv's bare-metal ladder, read-only.
#[derive(Parser)]
#[command(version)]
struct Cli {
    /// The directory to write the records to
    #[arg(long)]
    out: PathBuf,
    /// The root of the file system to read, such as a fixture tree
    #[arg(long, default_value = "/")]
    root: PathBuf,
}

/// What the collectors read and write.
pub struct Ctx {
    /// The root of the file system to read: `/` on the machine.
    pub root: PathBuf,
    /// Where the records go.
    pub out: Out,
    /// CPUID and RDMSR on each CPU.
    pub cpu: Box<dyn Cpu>,
}

/// A collector: it writes its records, and fails if it couldn't read or write one.
type Collector = fn(&Ctx) -> Result<()>;

/// The collectors, by name, in the order they run: the predictions last.
const COLLECTORS: &[(&str, Collector)] = &[
    ("cpu", cpu::collect),
    ("vmx", vmx::collect),
    ("locks", locks::collect),
    ("firmware", firmware::collect),
    ("acpi", acpi::collect),
    ("dmar", dmar::collect),
    ("watchdog", watchdog::collect),
    ("devices", devices::collect),
    ("predict", predict::collect),
];

/// summary.json: each collector's outcome, in the order they ran.
#[derive(Serialize)]
struct Summary<'a> {
    collectors: Vec<Outcome<'a>>,
}

/// A collector's outcome.
#[derive(Serialize)]
struct Outcome<'a> {
    collector: &'a str,
    /// "ok", or why the collector failed.
    result: String,
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    let ctx = Ctx {
        root: cli.root.clone(),
        out: Out::new(cli.out),
        cpu: Box::new(Native { root: cli.root }),
    };
    match run(&ctx, COLLECTORS) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("hv-bm-probe: {error:#}");
            ExitCode::FAILURE
        }
    }
}

/// Runs every one of `collectors`, even after one fails, and then writes summary.json. Returns
/// whether they all succeeded.
fn run(ctx: &Ctx, collectors: &[(&str, Collector)]) -> Result<bool> {
    let mut outcomes = Vec::new();
    for &(collector, collect) in collectors {
        let result = match collect(ctx) {
            Ok(()) => "ok".to_owned(),
            Err(error) => {
                eprintln!("hv-bm-probe: {collector}: {error:#}");
                format!("{error:#}")
            }
        };
        outcomes.push(Outcome { collector, result });
    }
    let ok = outcomes.iter().all(|outcome| outcome.result == "ok");
    let summary = Summary {
        collectors: outcomes,
    };
    ctx.out.json("summary.json", &summary)?;
    Ok(ok)
}
