// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-testvmm runs a flat test payload in a child partition of hv's, and exits with the
//! payload's exit status, or with 3 if the payload resets its machine.

use std::fs;
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::{Context, Result};
use clap::Parser;
use hv_testvmm::{TestVm, bench_map, report};
use libhv::Hv;

/// Runs a flat test payload in a child partition of hv's: the payload runs from its first byte,
/// at 1 MiB, in 64-bit mode, prints to port 0xE9, and writes its exit status to port 0xF4, or
/// resets its machine through port 0xCF9, for which hv-testvmm exits with status 3, as OpenVMM
/// does under hvctl.
#[derive(Parser)]
#[command(version)]
struct Cli {
    /// The partition's memory, in MiB
    #[arg(long, default_value_t = 16)]
    memory_mib: u64,
    /// Runs map-payload under the map stress, with the VP's thread moving between CPUs: unmaps a
    /// guest page and maps it back ROUNDS times while the payload runs, and checks that the payload
    /// never reaches an unmapped page
    #[arg(long, value_name = "ROUNDS")]
    map_stress: Option<u32>,
    /// Runs probe-payload's GPA probes: answers its reads of addresses above its memory, where hv
    /// must map nothing, skips its writes, and checks that each access that exits is a probe
    #[arg(long, conflicts_with = "map_stress")]
    probe: bool,
    /// Completes the exit-latency benchmarks' writes to port 0xE0 and to guest page 0x3FFF_F000
    /// too, and prints the TSC's frequency and the RUN_VP round trips of their exits
    #[arg(long, conflicts_with_all = ["map_stress", "probe"])]
    bench: bool,
    /// Instead of running a payload, map and unmap this many MiB, with huge pages and with 4 KiB
    /// pages, and print the TSC's frequency and the MAP_GPA and UNMAP_GPA round trips
    #[arg(
        long,
        value_name = "MIB",
        conflicts_with_all = ["bench", "map_stress", "payload", "probe"]
    )]
    bench_map: Option<u64>,
    /// The payload's flat image
    #[arg(required_unless_present = "bench_map")]
    payload: Option<PathBuf>,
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
    let hv = Hv::open()?;
    let stdout = &mut io::stdout().lock();
    if let Some(mib) = cli.bench_map {
        writeln!(
            stdout,
            "perf: tsc-frequency hz={}",
            hv.info()?.tsc_frequency
        )?;
        bench_map(&hv, mib, stdout)?;
        return Ok(0);
    }
    let payload = cli.payload.as_ref().context("no payload to run")?;
    let image =
        fs::read(payload).with_context(|| format!("failed to read {}", payload.display()))?;
    if let Some(rounds) = cli.map_stress {
        let mut vm = TestVm::with_window(&hv, cli.memory_mib, &image)?;
        return vm.run_map_stress(rounds, stdout);
    }
    let mut vm = TestVm::new(&hv, cli.memory_mib, &image)?;
    if cli.probe {
        return vm.run_probes(stdout);
    }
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
