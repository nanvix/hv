// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's watchdog (docs/architecture/crash-diagnostics.md): it turns a CPU that stays in hv, hung,
//! instead of going back to its partition, into a fatal error that reports where the CPU is.
//!
//! Each CPU stamps the TSC when it enters hv to handle a partition's exit ([`enter`]), and clears
//! the stamp when it goes back ([`leave`]). A CPU in hv checks the others now and then
//! ([`check`]), and times each stamp on its own TSC. One whose stamp it has seen for longer than
//! the threshold gets an NMI that asks it to report: its NMI handler logs where the NMI interrupted
//! it and stops hv ([`report`]). If no report comes in time, because that CPU blocks NMIs, the
//! checking CPU stops hv itself. The watchdog needs another CPU that enters hv while the hang
//! lasts, and a calibrated TSC.

use core::sync::atomic::Ordering;

use hv_intrinsics::cpu;
use hv_smp::tsc::ticks;

use crate::log::error;
use crate::nmi::Frame;
use crate::percpu::{self, PerCpu};
use crate::{smp, stop, tsc};

/// How long a CPU may stay in hv for a partition before the watchdog stops hv, in microseconds, on
/// bare metal.
const THRESHOLD_US: u64 = 2_000_000;
/// How often a CPU checks the others, at most, in microseconds.
const INTERVAL_US: u64 = 100_000;
/// How long a check waits for the stuck CPU to report, in microseconds, on bare metal.
const REPORT_US: u64 = 100_000;
/// How many times longer the threshold and the wait for the report are under a hypervisor. hv's
/// CPUs are then vCPUs, which the host may deschedule in hv as anywhere else, and a vCPU that it
/// doesn't run for longer than the threshold looks stuck. Under nested CI, a false stop then takes
/// a host stall of 10 s, in the short time that a CPU spends in hv for an exit.
const NESTED_SCALE: u64 = 5;
/// CPUID.01H:ECX\[31\]: a hypervisor is present.
const CPUID_HYPERVISOR: u32 = 1 << 31;

/// The threshold and the wait for the report, in microseconds: [`NESTED_SCALE`] times longer under
/// a hypervisor.
fn limits() -> (u64, u64) {
    let scale = if cpu::cpuid(1, 0).ecx & CPUID_HYPERVISOR != 0 {
        NESTED_SCALE
    } else {
        1
    };
    (THRESHOLD_US * scale, REPORT_US * scale)
}

/// Marks this CPU as in hv for a partition, from now on: at a VM exit.
pub fn enter() {
    // 0 means the CPU isn't in hv for a partition.
    let now = cpu::read_tsc().max(1);
    percpu::current().in_hv_since.store(now, Ordering::Release);
}

/// Starts this CPU's stay in hv anew, if it's in hv for a partition: once the firmware's SMI handler,
/// which hv can't hurry, may have taken part of it (`smi`).
pub fn restart() {
    if percpu::current().in_hv_since.load(Ordering::Relaxed) != 0 {
        enter();
    }
}

/// How long a CPU may stay in hv for a partition before the watchdog stops hv, in microseconds.
pub fn threshold_us() -> u64 {
    limits().0
}

/// Marks this CPU as back in its partition: right before a VM entry.
pub fn leave() {
    percpu::current().in_hv_since.store(0, Ordering::Release);
}

/// Checks the other CPUs, at most every 100 ms on this CPU, unless hv is stopping. A CPU whose
/// stamp this CPU's checks have seen for longer than 2 s (10 s under a hypervisor) gets an NMI that
/// asks it to report and stop hv; if it doesn't stop hv within 100 ms (500 ms), this CPU does.
/// Before calibration, the TSC can't tell how long a CPU has been in hv, so nothing happens.
pub fn check() {
    let hz = tsc::hz();
    if hz == 0 || stop::stopping() {
        return;
    }
    let me = percpu::current();
    let now = cpu::read_tsc();
    if now.wrapping_sub(me.checked.load(Ordering::Relaxed)) < ticks(hz, INTERVAL_US) {
        return;
    }
    me.checked.store(now, Ordering::Relaxed);
    let (threshold, report) = limits();
    for cpu in percpu::cpus() {
        if cpu.index == me.index {
            continue;
        }
        let slot = cpu.index as usize;
        let since = cpu.in_hv_since.load(Ordering::Acquire);
        // The stamp comes from the CPU's own TSC, which this CPU's may be ahead of or behind, so a
        // check never compares it with this CPU's TSC: it times the stamp on this CPU's TSC, from
        // when the checks first saw it.
        let now = cpu::read_tsc();
        if since == 0 || me.seen[slot].load(Ordering::Relaxed) != since {
            me.seen[slot].store(since, Ordering::Relaxed);
            me.seen_at[slot].store(now, Ordering::Relaxed);
            continue;
        }
        let elapsed = now.saturating_sub(me.seen_at[slot].load(Ordering::Relaxed));
        if elapsed < ticks(hz, threshold) {
            continue;
        }
        cpu.report.store(true, Ordering::Release);
        smp::kick(cpu);
        // Once the stuck CPU reports, stopping hv parks this one.
        let _ = tsc::wait(report, stop::stopping);
        if !stop::stopping() && cpu.in_hv_since.load(Ordering::Acquire) != since {
            // The CPU went back to its partition, or entered hv again, meanwhile: it wasn't stuck.
            // The report flag stays set: the CPU's NMI handler consumes it, and ignores it unless
            // the CPU is past the threshold then, and another check may have set it since, for a
            // later stay in hv, which clearing it here would lose.
            continue;
        }
        let stuck = milliseconds(elapsed, hz);
        stop::fatal(|| {
            error!(
                "watchdog: CPU {} has been in hv for at least {stuck} ms, and doesn't answer NMIs",
                cpu.index
            );
        });
    }
}

/// Whether `cpu`, whose NMI handler found its report flag set, has still been in hv for a
/// partition for longer than the threshold, by its own TSC: it may have gone back to its partition
/// since the check, and its NMI is then only a kick.
pub fn stuck(cpu: &PerCpu) -> bool {
    let since = cpu.in_hv_since.load(Ordering::Acquire);
    let hz = tsc::hz();
    since != 0 && hz != 0 && cpu::read_tsc().saturating_sub(since) >= ticks(hz, limits().0)
}

/// Reports, from this CPU's NMI handler, that the watchdog found it in hv for too long, with where
/// the NMI interrupted it, and stops hv.
pub fn report(cpu: &PerCpu, frame: &Frame) -> ! {
    let since = cpu.in_hv_since.load(Ordering::Acquire);
    let stuck = milliseconds(cpu::read_tsc().saturating_sub(since), tsc::hz());
    stop::fatal(|| {
        error!("watchdog: CPU {} has been in hv for {stuck} ms", cpu.index);
        error!(
            "watchdog: it was at RIP {:#x}, RSP {:#x}, RFLAGS {:#x}",
            frame.rip, frame.rsp, frame.rflags
        );
    })
}

/// `elapsed` TSC ticks, in milliseconds, at `hz`.
fn milliseconds(elapsed: u64, hz: u64) -> u64 {
    (u128::from(elapsed) * 1000 / u128::from(hz.max(1))) as u64
}
