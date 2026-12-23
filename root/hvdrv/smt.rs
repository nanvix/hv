// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Whether any of the root's cores has two threads online (docs/hvdrv.md, "SMT siblings"), by the
//! CPUs' x2APIC IDs. The kernel's `sched_smt_active()` doesn't tell: Linux turns it on only once
//! two threads are in each other's sibling masks, so it stays off where Linux pairs no core's
//! threads, whatever runs on them.

use core::sync::atomic::{AtomicBool, Ordering};

use kernel::{bindings, cpu, prelude::*};

use crate::{cores, helpers};

/// Whether any core has two threads online. A CPU that comes online sets it before it runs user
/// tasks; one that goes offline leaves it set until the next [`refresh`].
static SHARED: AtomicBool = AtomicBool::new(false);

/// Whether the kernel doesn't pair two such threads of a core (`cores::unpaired`), so that its core
/// scheduling runs threads with different cookies on them at once. Kept as `SHARED` is.
static UNPAIRED: AtomicBool = AtomicBool::new(false);

/// Finds out whether any core has two threads online, and whether the kernel pairs them, and logs
/// each change. The caller is a CPU hotplug callback, or holds CPU hotplug off.
pub(crate) fn refresh() {
    // SAFETY: The CPU is below `nr_cpu_ids`.
    let online = |cpu| unsafe { helpers::hvdrv_cpu_online(cpu) };
    // SAFETY: As above.
    let core = |cpu| unsafe { helpers::hvdrv_core(cpu) };
    // SAFETY: As above, for both CPUs.
    let sibling = |cpu, other| unsafe { helpers::hvdrv_sibling(cpu, other) };
    let count = cpu::nr_cpu_ids();
    let unpaired = cores::unpaired(count, online, core, sibling);
    let shared = cores::sharing(count, online, core);
    // `UNPAIRED` comes first, so a thread that finds `SHARED` newly set finds it up to date.
    let was_unpaired = UNPAIRED.swap(unpaired.is_some(), Ordering::SeqCst);
    let was_shared = SHARED.swap(shared.is_some(), Ordering::SeqCst);
    if (was_unpaired, was_shared) == (unpaired.is_some(), shared.is_some()) {
        return;
    }
    match (unpaired, shared) {
        (Some((a, b)), _) => pr_err!(
            "CPUs {a} and {b} are threads of one core that the kernel doesn't pair: no VP runs\n"
        ),
        (None, Some((a, b))) => pr_info!(
            "CPUs {a} and {b} are threads of one core: a partition needs a cookie of its own\n"
        ),
        (None, None) => pr_info!("no core has two threads online\n"),
    }
}

/// Whether a partition's VPs may run: with a cookie that's the partition's alone, if the kernel
/// pairs each core's threads, or while no core has two threads online.
pub(crate) fn allows(cookie: bool) -> bool {
    !SHARED.load(Ordering::SeqCst) || (cookie && !UNPAIRED.load(Ordering::SeqCst))
}

/// [`allows`], but looks at the CPUs again before it says no, since one that went offline leaves
/// both set. Not for CPU hotplug callbacks.
pub(crate) fn allows_now(cookie: bool) -> bool {
    if allows(cookie) {
        return true;
    }
    // SAFETY: The thread runs in process context, and holds no lock that a hotplug callback takes.
    unsafe { bindings::cpus_read_lock() };
    refresh();
    let allowed = allows(cookie);
    // SAFETY: Undoes the above.
    unsafe { bindings::cpus_read_unlock() };
    allowed
}
