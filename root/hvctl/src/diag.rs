// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's log and counters, which `hvctl log` and `hvctl stats` read through `/dev/hv`.

use std::io::{self, Write};
use std::thread;
use std::time::Duration;

use anyhow::{Context, Result, ensure};
use libhv::hv_abi::diag::{EXIT_OTHER, ExitCounts, ExitStats, FrameStats, HvStats};
use libhv::{Hv, LogChunk};

/// How long `hvctl log --follow` waits at the log's end before it reads again.
const POLL: Duration = Duration::from_millis(250);

/// Writes hv's log to `out`, from the oldest byte that hv keeps, up to its end; with `follow`,
/// keeps writing what hv logs next. A closed pipe ends it quietly.
pub fn log(hv: &Hv, out: &mut impl Write, follow: bool) -> Result<()> {
    let (mut position, mut line_start) = (0, true);
    loop {
        let chunk = hv.read_log(position)?;
        position = chunk.next;
        match write(out, &chunk, line_start) {
            Err(error) if error.kind() == io::ErrorKind::BrokenPipe => return Ok(()),
            result => result.context("failed to write hv's log")?,
        }
        if let Some(&last) = chunk.bytes.last() {
            line_start = last == b'\n';
        }
        if chunk.bytes.is_empty() {
            if !follow {
                return Ok(());
            }
            thread::sleep(POLL);
        }
    }
}

/// Writes `chunk`, after a line that marks what hv overwrote before it, if anything. A read can
/// end inside a record, so the mark starts a new line unless `line_start` says that the output
/// so far ends one.
fn write(out: &mut impl Write, chunk: &LogChunk, line_start: bool) -> io::Result<()> {
    if chunk.lost != 0 {
        if !line_start {
            writeln!(out)?;
        }
        writeln!(
            out,
            "[hvctl: hv overwrote {} bytes of its log here]",
            chunk.lost
        )?;
    }
    out.write_all(&chunk.bytes)?;
    out.flush()
}

/// Writes hv's counters to `out`, a `name value` line each. When hv reports its partition limit,
/// which counts the root, `partitions_max` follows `partitions`: the most children that hv holds.
pub fn stats(hv: &Hv, out: &mut impl Write) -> Result<()> {
    let HvStats {
        partitions,
        pool_frames,
        pool_free,
        log_bytes,
    } = hv.stats()?;
    let mut lines = vec![("partitions", partitions)];
    if let Some(children) = max_children(hv)? {
        lines.push(("partitions_max", children.into()));
    }
    lines.extend([
        ("pool_frames", pool_frames),
        ("pool_free", pool_free),
        ("log_bytes", log_bytes),
    ]);
    for (name, value) in lines {
        writeln!(out, "{name:<14} {value}")?;
    }
    Ok(())
}

/// Checks that hv holds fewer children than the most it can, when it reports its partition limit,
/// so that a VMM can create one more.
pub fn room(hv: &Hv) -> Result<()> {
    if let Some(max) = max_children(hv)? {
        let children = hv.stats()?.partitions;
        ensure!(
            children < max.into(),
            "hv holds as many children as it can ({max}, partitions_max in `hvctl stats`): stop \
             one first"
        );
    }
    Ok(())
}

/// The most children that hv holds, one fewer than its partition limit, which counts the root;
/// `None` from an hv that doesn't report the limit.
fn max_children(hv: &Hv) -> Result<Option<u32>> {
    Ok(hv.info()?.max_partitions.checked_sub(1))
}

/// Writes the census of hv's frames to `out`, a `name value` line each: the frames that hv's frame
/// table covers, then each owner's, which add up to them.
pub fn frame_stats(hv: &Hv, out: &mut impl Write) -> Result<()> {
    let FrameStats {
        frames,
        hv: hv_frames,
        root,
        shared,
        pool_free,
        pool_used,
        reserved,
    } = hv.frame_stats()?;
    let lines = [
        ("frames", frames),
        ("hv", hv_frames),
        ("root", root),
        ("shared", shared),
        ("pool_free", pool_free),
        ("pool_used", pool_used),
        ("reserved", reserved),
    ];
    for (name, value) in lines {
        writeln!(out, "{name:<14} {value}")?;
    }
    Ok(())
}

/// Writes hv's VM exits to `out`: a line for each basic exit reason that the root's or the
/// children's VPs exited for, with its number, its name, and the two counts, after a header, then
/// one for the exits of a kind that VMX has no basic reason for (`other`), if there were any. An
/// hv from before that count leaves it out of its output, which reads as zero there.
pub fn exit_stats(hv: &Hv, out: &mut impl Write) -> Result<()> {
    let ExitStats { reasons, other } = hv.exit_stats()?;
    let header = ("reason", "name", "root", "children");
    writeln!(
        out,
        "{:<6} {:<20} {:>20} {:>20}",
        header.0, header.1, header.2, header.3
    )?;
    let named = reasons.iter().enumerate().map(|(reason, counts)| {
        let name = EXIT_REASON_NAMES.get(reason).copied().unwrap_or_default();
        (reason, name, counts)
    });
    for (reason, name, counts) in named.chain([(EXIT_OTHER, "other", &other)]) {
        if counts.root != 0 || counts.children != 0 {
            let ExitCounts { root, children } = counts;
            writeln!(out, "{reason:<6} {name:<20} {root:>20} {children:>20}")?;
        }
    }
    Ok(())
}

/// The names of the VMX basic exit reasons (SDM Vol. 3D, Appendix C), by number: Linux's names
/// (`VMX_EXIT_REASONS`), and names in their style for the reasons that Linux doesn't name. The SDM
/// leaves the empty ones unused.
const EXIT_REASON_NAMES: [&str; 80] = [
    "EXCEPTION_NMI",
    "EXTERNAL_INTERRUPT",
    "TRIPLE_FAULT",
    "INIT_SIGNAL",
    "SIPI_SIGNAL",
    "IO_SMI",
    "OTHER_SMI",
    "INTERRUPT_WINDOW",
    "NMI_WINDOW",
    "TASK_SWITCH",
    "CPUID",
    "GETSEC",
    "HLT",
    "INVD",
    "INVLPG",
    "RDPMC",
    "RDTSC",
    "RSM",
    "VMCALL",
    "VMCLEAR",
    "VMLAUNCH",
    "VMPTRLD",
    "VMPTRST",
    "VMREAD",
    "VMRESUME",
    "VMWRITE",
    "VMOFF",
    "VMON",
    "CR_ACCESS",
    "DR_ACCESS",
    "IO_INSTRUCTION",
    "MSR_READ",
    "MSR_WRITE",
    "INVALID_STATE",
    "MSR_LOAD_FAIL",
    "",
    "MWAIT_INSTRUCTION",
    "MONITOR_TRAP_FLAG",
    "",
    "MONITOR_INSTRUCTION",
    "PAUSE_INSTRUCTION",
    "MCE_DURING_VMENTRY",
    "",
    "TPR_BELOW_THRESHOLD",
    "APIC_ACCESS",
    "EOI_INDUCED",
    "GDTR_IDTR",
    "LDTR_TR",
    "EPT_VIOLATION",
    "EPT_MISCONFIG",
    "INVEPT",
    "RDTSCP",
    "PREEMPTION_TIMER",
    "INVVPID",
    "WBINVD",
    "XSETBV",
    "APIC_WRITE",
    "RDRAND",
    "INVPCID",
    "VMFUNC",
    "ENCLS",
    "RDSEED",
    "PML_FULL",
    "XSAVES",
    "XRSTORS",
    "PCONFIG",
    "SPP",
    "UMWAIT",
    "TPAUSE",
    "LOADIWKEY",
    "ENCLV",
    "",
    "ENQCMD_PASID_FAIL",
    "ENQCMDS_PASID_FAIL",
    "BUS_LOCK",
    "NOTIFY",
    "SEAMCALL",
    "TDCALL",
    "RDMSRLIST",
    "WRMSRLIST",
];

#[cfg(test)]
mod tests;
