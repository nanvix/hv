// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's log and counters, which `hvctl log` and `hvctl stats` read through `/dev/hv`.

use std::io::{self, Write};
use std::thread;
use std::time::Duration;

use anyhow::{Context, Result, ensure};
use libhv::hv_abi::diag::HvStats;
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

#[cfg(test)]
mod tests;
