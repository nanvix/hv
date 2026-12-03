// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-testvmm runs a flat test payload in a child partition of hv's, and exits with the
//! payload's exit status.

use std::fs;
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::{Context, Result};
use clap::Parser;
use hv_testvmm::{TestVm, report};
use libhv::Hv;

/// Runs a flat test payload in a child partition of hv's: the payload runs from its first byte,
/// at 1 MiB, in 64-bit mode, prints to port 0xE9, and writes its exit status to port 0xF4.
#[derive(Parser)]
#[command(version)]
struct Cli {
    /// The partition's memory, in MiB
    #[arg(long, default_value_t = 16)]
    memory_mib: u64,
    /// Complete the exit-latency benchmarks' writes to port 0xE0 and to guest page 0x3FFF_F000
    /// too, and print the TSC's frequency and the RUN_VP round trips of their exits
    #[arg(long)]
    bench: bool,
    /// The payload's flat image
    payload: PathBuf,
}

fn main() -> ExitCode {
    match run(&Cli::parse()) {
        Ok(status) => ExitCode::from(status),
        Err(error) => {
            eprintln!("hv-testvmm: {error:#}");
            ExitCode::FAILURE
        }
    }
}

fn run(cli: &Cli) -> Result<u8> {
    let payload = &cli.payload;
    let image =
        fs::read(payload).with_context(|| format!("failed to read {}", payload.display()))?;
    let hv = Hv::open()?;
    let mut vm = TestVm::new(&hv, cli.memory_mib, &image)?;
    let stdout = &mut io::stdout().lock();
    if !cli.bench {
        return vm.run(stdout);
    }
    let (status, mut trips) = vm.run_bench(stdout)?;
    writeln!(
        stdout,
        "perf: tsc-frequency hz={}",
        hv.info()?.tsc_frequency
    )?;
    report(stdout, "run-vp-pio", &mut trips.pio)?;
    report(stdout, "run-vp-mmio", &mut trips.mmio)?;
    Ok(status)
}
