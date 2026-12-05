//! A ladder's run (`[usb] ladder`): what HVRESULTS must hold once the stick powered itself off
//! (docs/bare-metal.md, "Unattended runs"). The run's records must say that it ended, as `[ladder]`
//! says if the scenario has one, with its steps' results; its bundle must be whole; and the report
//! must read the bundle without a problem.

use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, Read};
use std::path::{Component, Path};

use anyhow::{Context, Result, ensure};
use flate2::read::MultiGzDecoder;
use hv_bm::state::State;
use serde::Serialize;
use sha2::{Digest, Sha256};
use tar::{Archive, EntryType};

use super::RESULTS_COPY;
use super::scenario::{Ladder, Scenario};
use crate::bare_metal;

/// Where a ladder's run unpacks the bundle, and writes its report, in its directory.
const UNPACKED: &str = "bundle";
const REPORT: &str = "report";

/// The members that a bundle may hold at most: its run writes a few files for each boot.
const MAX_MEMBERS: usize = 1 << 16;

/// The most that state.json and a bundle's `.sha256` may hold, which the guest writes too: the
/// runner's state takes a few KiB, and sha256sum's line about 100 bytes.
const MAX_STATE: u64 = 1 << 20;
const MAX_SUM: u64 = 1 << 10;

/// Checks the copy of HVRESULTS in `dir` after `scenario`'s run, against its `[ladder]` if any,
/// unpacks the run's bundle there, and writes its report there, as `cargo xtask bare-metal report`
/// does.
pub fn check(scenario: &Scenario, dir: &Path) -> Result<()> {
    let results = dir.join(RESULTS_COPY);
    let text = read_small(&results.join("state.json"), MAX_STATE)
        .context("HVRESULTS has no state.json that the runner wrote")?;
    let state = State::parse(&text).context("state.json")?;
    match &scenario.ladder {
        Some(expected) => check_state(&state, expected)?,
        None => ensure!(state.end.is_some(), "the run hasn't ended"),
    }
    let bundles = results.join("bundles");
    let bundle = bundles.join(format!("{}.tar.gz", state.run));
    check_sum(&bundle, &bundles.join(format!("{}.sha256", state.run)))?;
    let unpacked = dir.join(UNPACKED);
    match fs::remove_dir_all(&unpacked) {
        Err(error) if error.kind() != io::ErrorKind::NotFound => {
            return Err(error).context("failed to remove the last run's unpacked bundle");
        }
        _ => {}
    }
    fs::create_dir_all(&unpacked)
        .with_context(|| format!("failed to create {}", unpacked.display()))?;
    // The bundle's files were the volume's, and tar's headers and padding take at most as much.
    let volume = (scenario.usb.as_ref()).map_or(0, |usb| usb.results_mib << 20);
    unpack(&bundle, &state.run, &unpacked, 2 * volume).context("failed to unpack the bundle")?;
    let problems = bare_metal::report(&unpacked.join(&state.run), &dir.join(REPORT))
        .context("the report doesn't read the bundle")?;
    ensure!(
        problems.is_empty(),
        "the report found problems in the bundle: {}",
        problems.join("; ")
    );
    Ok(())
}

/// Checks that `state`'s run ended as `expected` says, and that each step that `expected` names
/// ended so.
fn check_state(state: &State, expected: &Ladder) -> Result<()> {
    let end = state.end.as_ref().map_or("not yet".to_owned(), name);
    ensure!(
        state.end == Some(expected.end),
        "the run ended {end}, not {}",
        name(&expected.end)
    );
    for (step, outcome) in &expected.steps {
        let result = (state.results.iter())
            .find(|result| result.step == *step)
            .with_context(|| format!("the run has no result for the step {step}"))?;
        let why = (result.reason.as_deref()).map_or(String::new(), |why| format!(": {why}"));
        ensure!(
            result.result == *outcome,
            "the step {step} ended {}, not {}{why}",
            name(&result.result),
            name(outcome)
        );
    }
    Ok(())
}

/// Unpacks the bundle at `bundle`, the run `run`'s, into `to`. The guest wrote it, sum and all, so
/// every member must be a directory or a regular file inside `<run>/`: anything else, such as a
/// link or a FIFO, fails the check before anything is written. So do more than [`MAX_MEMBERS`]
/// members, and more than `limit` bytes of tar's stream, headers and all.
fn unpack(bundle: &Path, run: &str, to: &Path, limit: u64) -> Result<()> {
    // Each pass decodes the whole stream, since tar reads through the data that it skips. Like
    // gzip, the decoder reads every gzip member that the file holds, not only the first.
    let open = || -> Result<Archive<Budget<MultiGzDecoder<File>>>> {
        let file =
            File::open(bundle).with_context(|| format!("failed to open {}", bundle.display()))?;
        Ok(Archive::new(Budget(MultiGzDecoder::new(file), limit)))
    };
    let mut archive = open()?;
    for (count, entry) in archive.entries()?.enumerate() {
        ensure!(
            count < MAX_MEMBERS,
            "the bundle has more than {MAX_MEMBERS} members"
        );
        let entry = entry?;
        let path = entry.path()?;
        let kind = entry.header().entry_type();
        ensure!(
            matches!(kind, EntryType::Regular | EntryType::Directory),
            "the bundle's {} is neither a file nor a directory",
            path.display()
        );
        let mut parts = path.components();
        let inside = parts.next() == Some(Component::Normal(run.as_ref()))
            && parts.all(|part| matches!(part, Component::Normal(_)));
        ensure!(
            inside,
            "the bundle's {} isn't inside {run}/",
            path.display()
        );
    }
    // tar stops at its end marker, so only reading on to the stream's end has gzip check every
    // member's trailer: its data's CRC-32 and size.
    io::copy(&mut archive.into_inner(), &mut io::sink())
        .context("the bundle's gzip stream doesn't end whole")?;
    for entry in open()?.entries()?.take(MAX_MEMBERS) {
        entry?.unpack_in(to)?;
    }
    Ok(())
}

/// A reader of tar's stream that fails once it has read more than its limit, the second field.
struct Budget<R>(R, u64);

impl<R: Read> Read for Budget<R> {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        let read = self.0.read(buffer)?;
        self.1 = (self.1.checked_sub(read as u64))
            .ok_or_else(|| io::Error::other("the bundle unpacks to more than its limit"))?;
        Ok(read)
    }
}

/// Checks that `sum`, as sha256sum writes it, holds the SHA-256 of `bundle`, read a block at a
/// time.
fn check_sum(bundle: &Path, sum: &Path) -> Result<()> {
    let file =
        File::open(bundle).with_context(|| format!("HVRESULTS lacks {}", bundle.display()))?;
    let (mut reader, mut hasher) = (BufReader::with_capacity(64 << 10, file), Sha256::new());
    loop {
        let block = (reader.fill_buf()).context("failed to read the bundle")?;
        if block.is_empty() {
            break;
        }
        hasher.update(block);
        let length = block.len();
        reader.consume(length);
    }
    let digest: String = (hasher.finalize().iter())
        .map(|byte| format!("{byte:02x}"))
        .collect();
    let text = read_small(sum, MAX_SUM)?;
    let listed = text.split_whitespace().next().unwrap_or_default();
    ensure!(
        listed.eq_ignore_ascii_case(&digest),
        "{} doesn't hold the bundle's SHA-256",
        sum.display()
    );
    Ok(())
}

/// The text of the file at `path`, which must hold at most `limit` bytes, since the guest wrote it.
fn read_small(path: &Path, limit: u64) -> Result<String> {
    let file = File::open(path).with_context(|| format!("HVRESULTS lacks {}", path.display()))?;
    let mut text = String::new();
    (file.take(limit + 1).read_to_string(&mut text))
        .with_context(|| format!("failed to read {}", path.display()))?;
    ensure!(
        text.len() as u64 <= limit,
        "{} holds more than {limit} bytes",
        path.display()
    );
    Ok(text)
}

/// The name that the formats give `value`, as state.json writes it.
fn name(value: &impl Serialize) -> String {
    let json = serde_json::to_string(value).unwrap_or_default();
    json.trim_matches('"').to_owned()
}

#[cfg(test)]
mod tests;
