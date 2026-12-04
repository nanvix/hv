// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The exit-latency microbenchmarks' VMM side (`perf-hardening`): `hv-testvmm --bench` runs a
//! payload such as perf-payload (tests/perf-payload) with two more devices, which it completes and
//! does nothing else with: `OUT` to [`BENCH_PORT`], and writes to [`BENCH_MMIO`]'s page. It times
//! each RUN_VP ioctl that ends in one of their exits, from the call to its return, in TSC cycles.

use std::arch::asm;
use std::io::{self, Write};

use anyhow::{Result, bail, ensure};
use libhv::hv_abi::message::{AccessType, IoPortIntercept, MemoryIntercept, MessageType};
use libhv::hv_abi::run_page::RegisterPage;
use libhv::{DispatchOutcome, Exit};

use crate::{TestVm, check_out, complete, skip, unexpected};

/// The port whose writes `--bench` completes.
pub const BENCH_PORT: u16 = 0xe0;
/// The guest page whose writes `--bench` completes: the first GiB's last, which the payload's page
/// tables map, and which no memory backs while the partition's memory stays below it.
pub const BENCH_MMIO: u64 = 0x3fff_f000;
/// `mov [rdi], eax`: the only access to the bench page that `--bench` completes.
const MMIO_WRITE: [u8; 2] = [0x89, 0x07];

/// The RUN_VP round trips that ended in the bench devices' exits, in TSC cycles.
#[derive(Debug, Default)]
pub struct RoundTrips {
    /// Those of `OUT`s to [`BENCH_PORT`].
    pub pio: Vec<u64>,
    /// Those of writes to [`BENCH_MMIO`]'s page.
    pub mmio: Vec<u64>,
}

/// A bench device's exit.
enum Bench {
    Port(IoPortIntercept),
    Mmio(MemoryIntercept),
}

impl TestVm {
    /// Runs the payload as [`TestVm::run`] does, and completes the bench devices' writes too,
    /// timing the RUN_VP ioctls that end in them. Returns the exit status and the round trips.
    pub fn run_bench(&mut self, console: &mut impl Write) -> Result<(u8, RoundTrips)> {
        ensure!(
            self.memory.size() <= BENCH_MMIO,
            "the partition's memory must stay below the bench page, at {BENCH_MMIO:#x}"
        );
        let mut trips = RoundTrips::default();
        loop {
            let start = tsc();
            let outcome = self.vp.dispatch()?;
            let cycles = tsc().wrapping_sub(start);
            if outcome == DispatchOutcome::Cancelled {
                continue;
            }
            let bench = match self.vp.exit() {
                Exit::IoPort(io) if io.port == BENCH_PORT => Some(Bench::Port(*io)),
                Exit::Memory(MessageType::UNMAPPED_GPA, memory)
                    if memory.gpa & !0xfff == BENCH_MMIO =>
                {
                    Some(Bench::Mmio(*memory))
                }
                _ => None,
            };
            match bench {
                Some(Bench::Port(io)) => {
                    check_out(&io)?;
                    skip(&mut self.vp, &io);
                    trips.pio.push(cycles);
                }
                Some(Bench::Mmio(memory)) => {
                    self.complete_mmio(&memory)?;
                    trips.mmio.push(cycles);
                }
                None => {
                    let io = match self.vp.exit() {
                        Exit::IoPort(io) => *io,
                        exit => bail!(unexpected(exit)),
                    };
                    if let Some(status) = complete(&mut self.vp, &io, console)? {
                        return Ok((status, trips));
                    }
                }
            }
        }
    }

    /// Completes a write to the bench page with [`MMIO_WRITE`], which hv-testvmm reads at RIP
    /// itself, since the page tables map it one to one, rather than rely on the intercept's
    /// instruction bytes.
    fn complete_mmio(&mut self, memory: &MemoryIntercept) -> Result<()> {
        let (rip, gpa) = (memory.header.rip, memory.gpa);
        let mut bytes = [0; MMIO_WRITE.len()];
        let fetched = self.memory.read(rip, &mut bytes);
        if memory.header.access_type != AccessType::WRITE || !fetched || bytes != MMIO_WRITE {
            bail!(
                "the payload's instruction at {rip:#x} accessed {gpa:#x}, in the bench page, other \
                 than with mov [rdi], eax"
            );
        }
        let registers = &mut self.vp.run_page().registers;
        registers.rip = rip + MMIO_WRITE.len() as u64;
        registers.dirty |= RegisterPage::DIRTY_INSTRUCTION_POINTER;
        Ok(())
    }
}

/// Writes the line of `samples`, `perf: <metric> n=<samples> median=<cycles> p99=<cycles>
/// unit=tsc`, as perf-payload writes its own; nothing if there are none. As perf-payload's, the
/// median is the sorted samples' element `n / 2`, the upper one for an even `n`, and the 99th
/// percentile their element `n * 99 / 100`: the nearest rank's, or the one above it when `n` is a
/// multiple of 100.
pub fn report(out: &mut impl Write, metric: &str, samples: &mut [u64]) -> io::Result<()> {
    let n = samples.len();
    if n == 0 {
        return Ok(());
    }
    samples.sort_unstable();
    let (median, p99) = (samples[n / 2], samples[n * 99 / 100]);
    writeln!(
        out,
        "perf: {metric} n={n} median={median} p99={p99} unit=tsc"
    )
}

/// The TSC, once every earlier instruction has completed, before any later one starts, so that a
/// read can start an interval as well as end one. The root's counts at its children's rate.
pub(crate) fn tsc() -> u64 {
    let (low, high): (u32, u32);
    // SAFETY: LFENCE and RDTSC only order execution and read the time-stamp counter.
    unsafe {
        asm!(
            "lfence",
            "rdtsc",
            "lfence",
            out("eax") low,
            out("edx") high,
            options(nomem, nostack, preserves_flags),
        )
    };
    u64::from(high) << 32 | u64::from(low)
}
