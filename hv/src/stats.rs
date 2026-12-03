// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's exit counters (docs/architecture/crash-diagnostics.md, "Counters"): the VM exits since boot,
//! by VMX basic exit reason, the root's VPs' apart from the children's. Each CPU counts its own
//! exits ([`exit`]), so counting takes no locked instruction and no cache line that another CPU
//! writes; the `Stats` call adds the CPUs' counts up ([`exits`]).

use core::sync::atomic::{AtomicU64, Ordering};

use hv_abi::diag::{EXIT_REASONS, ExitStats};

use crate::percpu::{self, MAX_CPUS};

/// The basic exit reason's bits in the exit-reason field (SDM Vol. 3C §28.2.1).
const BASIC_REASON: u32 = 0xffff;

/// One CPU's counts: for each basic exit reason below [`EXIT_REASONS`], the root's VPs' exits, then
/// the children's. Only that CPU writes them, and they start on a cache line of their own, so that
/// no other CPU's writes share their lines.
#[repr(C, align(64))]
struct Counts([[AtomicU64; 2]; EXIT_REASONS]);

/// Each CPU's counts, at its index. They start at zero, so the array lives in `.bss`.
static COUNTS: [Counts; MAX_CPUS] =
    [const { Counts([const { [const { AtomicU64::new(0) }; 2] }; EXIT_REASONS]) }; MAX_CPUS];

/// Counts a VM exit on this CPU, whose exit-reason field is `reason`, under its basic reason: a
/// VM-entry failure counts under its basic reason too. It's the root's VP's exit if `root`, and a
/// child's otherwise. hv counts no basic reason at or above [`EXIT_REASONS`].
#[allow(
    dead_code,
    reason = "the root's and the children's run loops call it, on the integration line"
)]
pub fn exit(root: bool, reason: u32) {
    let counts = &COUNTS[percpu::current().index as usize].0;
    let Some(pair) = counts.get((reason & BASIC_REASON) as usize) else {
        return;
    };
    let count = &pair[usize::from(!root)];
    // Only this CPU writes its counts, so a load and a store make the increment, without a locked
    // instruction; a CPU that adds the counts up meanwhile reads the old count or the new one.
    count.store(
        count.load(Ordering::Relaxed).wrapping_add(1),
        Ordering::Relaxed,
    );
}

/// The CPUs' counts, added up for the `Stats` call. The CPUs go on counting meanwhile, so while
/// VPs run, the sums aren't a snapshot.
#[allow(
    dead_code,
    reason = "the Stats call's glue calls it, on the hypercall line"
)]
pub fn exits() -> ExitStats {
    let mut stats = ExitStats::default();
    for cpu in percpu::cpus() {
        let counts = &COUNTS[cpu.index as usize].0;
        for (sum, pair) in stats.reasons.iter_mut().zip(counts) {
            sum.root = sum.root.wrapping_add(pair[0].load(Ordering::Relaxed));
            sum.children = sum.children.wrapping_add(pair[1].load(Ordering::Relaxed));
        }
    }
    stats
}
