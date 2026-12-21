// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Core scheduling of a partition's VMM (docs/hvctl.md, "Core scheduling"). With hv's SMT on
//! (`smt` in `hv.toml`, with #2599), every hardware thread of a core runs a root vCPU, and so any
//! partition's VPs. Linux's core scheduling picks a core's tasks together, giving its other threads
//! only tasks with the same cookie as the one picked, or idle, so each VMM gets a cookie of its
//! own, which the threads and processes that it starts inherit, its VP threads among them. What
//! that leaves, such as the root's kernel contexts, is in docs/threat-model.md.

use std::fs;
use std::io;

use anyhow::{Context, Result};

/// Where the root's kernel says whether its CPUs can have SMT siblings
/// (Documentation/ABI/testing/sysfs-devices-system-cpu).
const SMT_CONTROL: &str = "/sys/devices/system/cpu/smt/control";

/// Gives the calling process, which hvctl's `exec` runs before it starts any thread, a
/// core-scheduling cookie of its own, which the VMM that replaces it inherits. Nothing needs one
/// where the root's CPUs can't have SMT siblings active; anywhere else, a cookie that hvctl can't
/// create stops the VMM's start.
pub fn isolate() -> Result<()> {
    let control = fs::read_to_string(SMT_CONTROL).ok();
    isolate_with(control.as_deref(), create_cookie)
}

/// `isolate`, with the root's SMT control, `control`, and the cookie's creation, `create`.
fn isolate_with(control: Option<&str>, create: impl FnOnce() -> io::Result<()>) -> Result<()> {
    if !siblings_possible(control) {
        return Ok(());
    }
    create().context(
        "failed to give the VMM a core-scheduling cookie of its own, which isolates it from other \
         partitions on a core's SMT siblings",
    )
}

/// Whether the root's CPUs may have SMT siblings active, by its SMT control, `control`: unless the
/// processor has no SMT or SMT is off for good, and also where hvctl can't tell.
fn siblings_possible(control: Option<&str>) -> bool {
    !matches!(control.map(str::trim), Some("notsupported" | "forceoff"))
}

/// Creates a core-scheduling cookie for the calling thread group (`PR_SCHED_CORE_CREATE`).
fn create_cookie() -> io::Result<()> {
    // SAFETY: PR_SCHED_CORE_CREATE with PID 0 creates a cookie for the caller's thread group, and
    // takes no pointer.
    let result = unsafe {
        libc::prctl(
            libc::PR_SCHED_CORE,
            libc::PR_SCHED_CORE_CREATE as libc::c_ulong,
            0 as libc::c_ulong,
            libc::PR_SCHED_CORE_SCOPE_THREAD_GROUP as libc::c_ulong,
            0 as libc::c_ulong,
        )
    };
    if result != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

#[cfg(test)]
mod tests;
