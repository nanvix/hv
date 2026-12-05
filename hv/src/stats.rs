// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's exit counters (docs/architecture/crash-diagnostics.md, "Counters"): the VM exits since boot,
//! by VMX basic exit reason, the root's VPs' apart from the children's, at the index that the
//! backend gives each exit (`Backend::stats_reason`): under SVM, the basic reason that VMX gives
//! the same kind of exit, or `EXIT_OTHER`. Each CPU counts its own exits ([`exit`]), so counting
//! takes no locked instruction and no cache line that another CPU writes; the `Stats` call adds the
//! CPUs' counts up ([`exits`]).

use core::sync::atomic::{AtomicU64, Ordering};

use hv_abi::diag::{EXIT_OTHER, EXIT_REASONS, ExitStats};

use crate::percpu::{self, MAX_CPUS};

/// The counters of one CPU: one pair per basic exit reason below [`EXIT_REASONS`], then
/// [`EXIT_OTHER`]'s.
const SLOTS: usize = EXIT_OTHER + 1;

/// One CPU's counts: for each index below [`SLOTS`], the root's VPs' exits, then the children's.
/// Only that CPU writes them, and they start on a cache line of their own, so that no other CPU's
/// writes share their lines.
#[repr(C, align(64))]
struct Counts([[AtomicU64; 2]; SLOTS]);

/// Each CPU's counts, at its index. They start at zero, so the array lives in `.bss`.
static COUNTS: [Counts; MAX_CPUS] =
    [const { Counts([const { [const { AtomicU64::new(0) }; 2] }; SLOTS]) }; MAX_CPUS];

/// Counts a VM exit on this CPU at `index`, the one that the backend gives it
/// (`Backend::stats_reason`), if any: the root's VP's exit if `root`, and a child's otherwise.
/// hv counts nothing at an index at or above [`SLOTS`], and nothing for an exit without one.
pub fn exit(root: bool, index: Option<usize>) {
    let counts = &COUNTS[percpu::current().index as usize].0;
    let Some(pair) = index.and_then(|index| counts.get(index)) else {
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
pub fn exits() -> ExitStats {
    let mut stats = ExitStats::default();
    for cpu in percpu::cpus() {
        let counts = &COUNTS[cpu.index as usize].0;
        let sums = stats
            .reasons
            .iter_mut()
            .chain(core::iter::once(&mut stats.other));
        for (sum, pair) in sums.zip(counts) {
            sum.root = sum.root.wrapping_add(pair[0].load(Ordering::Relaxed));
            sum.children = sum.children.wrapping_add(pair[1].load(Ordering::Relaxed));
        }
    }
    stats
}

const _: () = assert!(EXIT_OTHER == EXIT_REASONS);
