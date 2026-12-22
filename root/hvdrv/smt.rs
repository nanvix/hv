// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Whether any of the root's cores has two threads online (docs/hvdrv.md, "SMT siblings"), by the
//! CPUs' x2APIC IDs. The kernel's `sched_smt_active()` doesn't tell: Linux turns it on only once
//! two threads are in each other's sibling masks, so it stays off where Linux pairs no core's
//! threads, whatever runs on them.

use core::sync::atomic::{AtomicBool, Ordering};

use kernel::{cpu, prelude::*};

use crate::{cores, helpers};

/// Whether any core has two threads online. A CPU that comes online sets it before it runs user
/// tasks; one that goes offline leaves it set until the next [`refresh`].
static SHARED: AtomicBool = AtomicBool::new(false);

/// Finds out whether any core has two threads online, and logs each change. The caller is a CPU
/// hotplug callback, or holds CPU hotplug off.
pub(crate) fn refresh() {
    // SAFETY: The CPU is below `nr_cpu_ids`.
    let online = |cpu| unsafe { helpers::hvdrv_cpu_online(cpu) };
    // SAFETY: As above.
    let core = |cpu| unsafe { helpers::hvdrv_core(cpu) };
    let pair = cores::sharing(cpu::nr_cpu_ids(), online, core);
    if SHARED.swap(pair.is_some(), Ordering::SeqCst) != pair.is_some() {
        match pair {
            Some((a, b)) => pr_info!("CPUs {a} and {b} are threads of one core\n"),
            None => pr_info!("no core has two threads online\n"),
        }
    }
}
