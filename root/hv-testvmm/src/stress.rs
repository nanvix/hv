// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The map stress (`--map-stress`; docs/PLAN.md section 9.4, `child-tests`): while the payload,
//! map-payload (tests/map-payload), reads and writes the window's pages, another thread unmaps them
//! one at a time and maps them back, round after round, from when the payload says that it has
//! touched every page, and the VP's thread moves to the next CPU at each exit for an unmapped page,
//! so that every CPU that it ran on may cache the partition's translations. hv must keep the
//! promise of each unmap (T4): once UnmapGpaPages returns, no CPU uses the page's translation.
//! While a page is unmapped, the VMM fills it with a sentinel and then checks that no write
//! changed it; it puts the page's contents back before it maps the page
//! again, so map-payload, which checks what it reads, would see the sentinel only through a read
//! that used the translation after the unmap.
//!
//! A payload that reads a sentinel flags the sentinel's round in the VM's memory, and the round
//! keeps its page unmapped until the payload's report ([`STALE_PORT`]). The VMM then unmaps and
//! maps back the flush page, from the VP's thread, so that hv flushes the VP's CPU for that unmap
//! (INVEPT under VMX) before the VP runs again there, and answers whether that round still kept
//! the page unmapped: a read that still finds the sentinel used a translation that outlived hv's
//! flush on the VP's CPU (docs/testing.md, "Stale translations in map-stress").

use std::io::Write;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::Duration;

use anyhow::{Context, Result, anyhow, bail};
use libhv::hv_abi::message::{AccessType, MessageType};
use libhv::{DispatchOutcome, Exit, MapFlags, Partition, Vp};

use crate::cpus::Cpus;
use crate::{Memory, TestVm, complete, skip, unexpected};

/// The window's first guest-physical page, above the VM's memory, in the GiB that the payload's
/// page tables map, as they map every GiB that the memory reaches.
pub const WINDOW: u64 = 0x200_0000;
/// The window's pages, each mapped on its own, so that each unmaps whole.
pub const WINDOW_PAGES: usize = 16;
/// The flush page, which the payload never reads: 2 MiB above the window, so that hv's tables map
/// it in another table than the window's.
pub const FLUSH_GPA: u64 = WINDOW + (2 << 20);
/// The guest-physical address of the stop word, in the VM's memory, between its page tables and
/// the payload: the VMM sets it to 1 once its rounds are done.
pub const STOP: u64 = 0x8000;
/// Where the VMM answers a stale read's report, in the VM's memory: [`ASKED`] from the start, then
/// [`HELD`] if the flagged round still kept its page unmapped and the VMM had hv flush the VP's
/// CPU, or [`LATE`] if the round had mapped its page again (map-payload's `STALE_ANSWER`).
pub const STALE_ANSWER: u64 = 0x8008;
pub const ASKED: u64 = 1;
pub const HELD: u64 = 2;
pub const LATE: u64 = 3;
/// Where map-payload flags a stale read at once, in the VM's memory, with the sentinel's round
/// plus 1, so that the round keeps its page unmapped until the report (map-payload's
/// `STALE_FLAG`). A later round of the same page isn't the flagged one.
pub const STALE_FLAG: u64 = 0x8010;
/// The port that the payload writes once it has read and written every page of the window, so
/// that their translations are in use: the rounds start then.
pub const READY_PORT: u16 = 0xf5;
/// The port at which the payload reports the stale read that it flagged in [`STALE_FLAG`].
pub const STALE_PORT: u16 = 0xf6;
const PAGE_SIZE: usize = 0x1000;
const WORDS: usize = PAGE_SIZE / size_of::<u64>();
/// The flush page's index in the window's memory, after the window's pages.
const FLUSH_PAGE: usize = WINDOW_PAGES;
/// A sentinel's tag, in the bits that map-payload's counts never reach (map-payload's
/// `SENTINEL_TAG`); its low bits are the round.
const SENTINEL_TAG: u64 = 0x5e57_1e00_0000_0000;
/// How long a page stays unmapped, with its sentinel, before the VMM checks it: the payload, which
/// writes each page in turn, reaches it many times over.
const SETTLE: Duration = Duration::from_millis(2);

/// The window: its memory, which the VMM maps page by page, and which pages are mapped.
pub(crate) struct Window {
    /// The window's pages, then the flush page.
    memory: Memory,
    state: Mutex<State>,
    /// Signaled when the payload is ready, a page is mapped again or let go, or the stress ends.
    changed: Condvar,
}

struct State {
    /// The payload has touched every page.
    ready: bool,
    mapped: [bool; WINDOW_PAGES],
    /// The stress has done all its rounds, and is about to set the stop word.
    done: bool,
    /// The stress has ended: no page will be mapped again.
    ended: bool,
    /// The round whose page is unmapped, from its unmap until it maps the page again.
    round: Option<u32>,
    /// The unmapped page that a stale read's report keeps unmapped.
    held: Option<usize>,
    /// The unmapped page that goes back without a hold: its round checks it and maps it again, or
    /// the VP's thread waits for it.
    restoring: Option<usize>,
}

impl Window {
    /// Allocates the window, which [`Window::map`] maps into a partition. Its owner must drop the
    /// partition first.
    pub(crate) fn new() -> Result<Self> {
        Ok(Self {
            memory: Memory::new((WINDOW_PAGES + 1) * PAGE_SIZE, PAGE_SIZE)?,
            state: Mutex::new(State {
                ready: false,
                mapped: [true; WINDOW_PAGES],
                done: false,
                ended: false,
                round: None,
                held: None,
                restoring: None,
            }),
            changed: Condvar::new(),
        })
    }

    /// Maps each of the window's pages into `partition`, readable and writable, and the flush
    /// page.
    pub(crate) fn map(&self, partition: &Partition) -> Result<()> {
        (0..=FLUSH_PAGE).try_for_each(|page| self.map_page(partition, page))
    }

    /// The first word of page `page`.
    fn page(&self, page: usize) -> *mut u64 {
        self.memory
            .ptr
            .as_ptr()
            .wrapping_add(page * PAGE_SIZE)
            .cast()
    }

    /// Where page `page` is mapped.
    fn gpa(page: usize) -> u64 {
        if page == FLUSH_PAGE {
            FLUSH_GPA
        } else {
            WINDOW + (page * PAGE_SIZE) as u64
        }
    }

    fn map_page(&self, partition: &Partition, page: usize) -> Result<()> {
        let flags = MapFlags {
            writable: true,
            executable: false,
        };
        // SAFETY: The window's memory outlives the partition: its owner drops the partition first
        // (`TestVm`'s fields drop in order, and `TestVm::build` makes the window before the
        // partition), and only raw pointers reach it.
        unsafe {
            partition.map_gpa_range(self.page(page).cast(), PAGE_SIZE, Self::gpa(page), flags)
        }?;
        Ok(())
    }

    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Unmaps round `round`'s page, and returns the page. It counts as unmapped before the call, so
    /// that the VP's thread waits at any exit that the unmap causes.
    fn unmap(&self, partition: &Partition, round: u32) -> Result<usize> {
        let page = round as usize % WINDOW_PAGES;
        {
            let mut state = self.state();
            state.mapped[page] = false;
            state.round = Some(round);
        }
        partition.unmap_gpa_range(Self::gpa(page), PAGE_SIZE as u64)?;
        Ok(page)
    }

    /// Maps page `page` again, and wakes the VP's thread if it waits for it.
    fn remap(&self, partition: &Partition, page: usize) -> Result<()> {
        self.map_page(partition, page)?;
        {
            let mut state = self.state();
            state.mapped[page] = true;
            state.round = None;
            state.restoring = None;
        }
        self.changed.notify_all();
        Ok(())
    }

    /// Keeps round `round`'s page unmapped for a stale read's report, if that round still has it
    /// unmapped and it doesn't go back already (`State::restoring`), and says whether it does.
    fn hold(&self, round: u32) -> bool {
        let page = round as usize % WINDOW_PAGES;
        let mut state = self.state();
        if state.round != Some(round) {
            return false;
        }
        if state.held != Some(page) && state.restoring != Some(page) {
            state.held = Some(page);
        }
        state.held == Some(page)
    }

    /// Lets the page that a report keeps unmapped go.
    fn release(&self) {
        self.state().held = None;
        self.changed.notify_all();
    }

    /// Waits until no report keeps page `page`, the current round's, unmapped, and marks the
    /// round as checking it.
    fn await_released(&self, page: usize) {
        let mut state = self.state();
        while state.held == Some(page) && !state.ended {
            state = (self.changed.wait(state)).unwrap_or_else(PoisonError::into_inner);
        }
        state.restoring = Some(page);
    }

    /// Unmaps the flush page and maps it back, from the calling thread: hv gives the partition
    /// its next generation, for which it flushes a CPU before the CPU enters the partition again.
    fn flush(&self, partition: &Partition) -> Result<()> {
        partition.unmap_gpa_range(FLUSH_GPA, PAGE_SIZE as u64)?;
        self.map_page(partition, FLUSH_PAGE)
    }

    /// Ends the stress: the VP's thread waits for no page from now on.
    fn end(&self) {
        {
            let mut state = self.state();
            state.ended = true;
            state.held = None;
        }
        self.changed.notify_all();
    }

    /// Notes that the stress has done all its rounds, before it sets the stop word: a payload that
    /// exits with status 0 before then hasn't waited for it.
    fn finish(&self) {
        self.state().done = true;
    }

    /// Notes that the payload has touched every page, which starts the rounds.
    fn start(&self) {
        self.state().ready = true;
        self.changed.notify_all();
    }

    /// Waits until the payload has touched every page, and says whether it has: it hasn't if the
    /// stress ended first.
    fn await_ready(&self) -> bool {
        let mut state = self.state();
        while !state.ready && !state.ended {
            state = (self.changed.wait(state)).unwrap_or_else(PoisonError::into_inner);
        }
        !state.ended
    }

    /// Waits until page `page` is mapped, and says whether it is: it isn't if the stress ended
    /// first. A report that keeps the page unmapped lets it go: the VP's access exited. Nor may a
    /// report hold the page from now on, since its round would then wait for the VP's thread, which
    /// waits for the round.
    fn await_mapped(&self, page: usize) -> bool {
        let mut state = self.state();
        if state.held == Some(page) {
            state.held = None;
            self.changed.notify_all();
        }
        if !state.mapped[page] {
            state.restoring = Some(page);
        }
        while !state.mapped[page] && !state.ended {
            state = (self.changed.wait(state)).unwrap_or_else(PoisonError::into_inner);
        }
        state.mapped[page]
    }

    /// Saves unmapped page `page`'s words in `saved`, and fills it with `sentinel`.
    fn fill(&self, page: usize, saved: &mut [u64; WORDS], sentinel: u64) {
        for (i, word) in saved.iter_mut().enumerate() {
            let at = self.page(page).wrapping_add(i);
            // SAFETY: The word is in the window's memory, which only raw pointers reach; the guest
            // may write it only through a translation that its unmap should have ended, which is
            // what `changed` looks for.
            unsafe {
                *word = at.read_volatile();
                at.write_volatile(sentinel);
            }
        }
    }

    /// The first word of unmapped page `page` that no longer holds `sentinel`, if any.
    fn changed(&self, page: usize, sentinel: u64) -> Option<usize> {
        // SAFETY: As in `fill`.
        (0..WORDS).find(|&i| unsafe { self.page(page).wrapping_add(i).read_volatile() } != sentinel)
    }

    /// Puts unmapped page `page`'s saved words back.
    fn restore(&self, page: usize, saved: &[u64; WORDS]) {
        for (i, &word) in saved.iter().enumerate() {
            // SAFETY: As in `fill`.
            unsafe { self.page(page).wrapping_add(i).write_volatile(word) };
        }
    }
}

/// A word of the VM's memory that the VMM and the payload share: the stop word, which the stress's
/// thread sets, the stale-read flag, which the payload sets and both of the VMM's threads read, or
/// the report's answer, which the VP's thread sets. The VMM accesses it atomically, with release
/// stores, so that a VMM thread that reads it, as a test's fake run does, sees the work before it.
#[derive(Clone, Copy)]
struct Shared(*mut u64);

// SAFETY: The word is in the VM's memory, which outlives the stress's threads; only raw pointers
// reach it.
unsafe impl Send for Shared {}

impl Shared {
    fn get(self) -> u64 {
        // SAFETY: As for `Send`: the word is in the VM's memory, aligned, and the VMM accesses it
        // only atomically; the guest accesses it, outside Rust's model.
        unsafe { AtomicU64::from_ptr(self.0) }.load(Ordering::Acquire)
    }

    fn set(self, value: u64) {
        // SAFETY: As in `get`.
        unsafe { AtomicU64::from_ptr(self.0) }.store(value, Ordering::Release);
    }

    /// The round that the payload flagged, if this is the stale-read flag.
    fn flagged(self) -> Option<u32> {
        self.get()
            .checked_sub(1)
            .and_then(|round| u32::try_from(round).ok())
    }
}

impl TestVm {
    /// Runs map-payload under the map stress, with its console output to `console`, and returns
    /// the payload's exit status: once the payload says that it's ready, `rounds` times, another
    /// thread unmaps a page of the window, checks that no write reaches it, and maps it back; then
    /// it sets the stop word, and the payload exits, after which the console gets a summary line.
    /// Fails if a write reached an unmapped page, or if the payload exits with status 0 before the
    /// rounds are done; the payload exits with status 2 if a read reached one, after its report.
    /// The VM needs its window ([`TestVm::with_window`]).
    pub fn run_map_stress(&mut self, rounds: u32, console: &mut impl Write) -> Result<u8> {
        let Self {
            vp,
            partition,
            window,
            memory,
        } = self;
        let window = window
            .as_ref()
            .context("the VM has no window for the map stress")?;
        let word = |gpa: u64| Shared(memory.ptr.as_ptr().wrapping_add(gpa as usize).cast());
        let (stop, answer, flag) = (word(STOP), word(STALE_ANSWER), word(STALE_FLAG));
        answer.set(ASKED);
        let partition = &*partition;
        let (ran, churned) = thread::scope(|scope| {
            let churn = scope.spawn(move || {
                let churned = churn(partition, window, rounds, flag);
                if matches!(churned, Ok(done) if done == rounds) {
                    window.finish();
                }
                stop.set(1);
                window.end();
                churned
            });
            let ran = run(vp, partition, window, answer, flag, console);
            // The payload has exited, or the run failed: the stress has nothing left to check.
            window.end();
            (ran, churn.join())
        });
        let rounds = churned.map_err(|_| anyhow!("the map stress's thread panicked"))??;
        let (status, exits, waited, cpus) = ran?;
        writeln!(
            console,
            "hv-testvmm: map stress: {rounds} rounds; exits for an unmapped page: {exits}; CPUs: \
             {cpus}"
        )
        .context("failed to write the console")?;
        if status == 0 && !waited {
            bail!("the payload exited with status 0 before the stress's rounds were done");
        }
        Ok(status)
    }
}

/// The stress's rounds, from when the payload is ready until `rounds` or the end of the stress:
/// each unmaps a page of the window, fills it with a sentinel, checks after [`SETTLE`] that no
/// write changed it, puts its contents back, and maps it again. A round that the payload flagged
/// in `flag` keeps its page unmapped until the report lets it go. Returns the rounds that it did.
fn churn(partition: &Partition, window: &Window, rounds: u32, flag: Shared) -> Result<u32> {
    if !window.await_ready() {
        return Ok(0);
    }
    let mut saved = [0; WORDS];
    for round in 0..rounds {
        if window.state().ended {
            return Ok(round);
        }
        let page = window.unmap(partition, round)?;
        let sentinel = SENTINEL_TAG | u64::from(round);
        window.fill(page, &mut saved, sentinel);
        thread::sleep(SETTLE);
        if flag.flagged() == Some(round) {
            window.hold(round);
        }
        window.await_released(page);
        if let Some(word) = window.changed(page, sentinel) {
            bail!(
                "round {round}: word {word} of the window's page {page} changed after its unmap \
                 returned"
            );
        }
        window.restore(page, &saved);
        window.remap(partition, page)?;
    }
    Ok(rounds)
}

/// Runs the VP until the payload exits, and returns its exit status, the exits for an unmapped
/// page of the window, whether the stress had done all its rounds when the payload exited, and the
/// CPUs that the VP's thread ran on. Such an exit waits until the page is mapped again, and moves
/// the VP's thread to the next CPU; the payload's write to [`READY_PORT`] starts the rounds. Its
/// write to [`STALE_PORT`] reports the stale read of the round that it flagged in `flag`: that
/// round's page stays unmapped if the round still has it unmapped, until the payload's next exit,
/// and hv flushes the VP's CPU, through an unmap in `partition`, before the VP runs again;
/// `answer` says which.
fn run(
    vp: &mut Vp,
    partition: &Partition,
    window: &Window,
    answer: Shared,
    flag: Shared,
    console: &mut impl Write,
) -> Result<(u8, u64, bool, usize)> {
    let mut cpus = Cpus::new()?;
    let mut exits = 0;
    loop {
        // Once the stress has ended, every page is mapped: no exit may report one unmapped.
        let ended = window.state().ended;
        if vp.dispatch()? == DispatchOutcome::Cancelled {
            continue;
        }
        let gpa = match vp.exit() {
            Exit::IoPort(io) => Err(*io),
            Exit::Memory(MessageType::UNMAPPED_GPA, memory) => Ok(memory.gpa),
            exit => bail!(unexpected(exit)),
        };
        match gpa {
            Err(io) if io.port == READY_PORT && io.header.access_type == AccessType::WRITE => {
                window.start();
                skip(vp, &io);
            }
            Err(io) if io.port == STALE_PORT && io.header.access_type == AccessType::WRITE => {
                // The VP's thread stays on its CPU, where the flush page's unmap gives the
                // partition the next generation, for which hv flushes the CPU before the VP's run.
                let held = flag.flagged().is_some_and(|round| window.hold(round));
                if held {
                    window.flush(partition)?;
                }
                answer.set(if held { HELD } else { LATE });
                skip(vp, &io);
            }
            Err(io) => {
                // A report's page goes back once the payload has read it again.
                window.release();
                // Whether the rounds were done when the port write came, before the console's
                // flush at the payload's exit, which may take long enough for them to end.
                let done = window.state().done;
                if let Some(status) = complete(vp, &io, console)? {
                    return Ok((status, exits, done, cpus.seen()));
                }
            }
            Ok(gpa) => {
                let page = (gpa.wrapping_sub(WINDOW) / PAGE_SIZE as u64) as usize;
                if page >= WINDOW_PAGES {
                    bail!("the payload accessed GPA {gpa:#x}, which isn't mapped");
                }
                if ended {
                    bail!("hv reported the window's page {page} unmapped after the stress ended");
                }
                if !window.await_mapped(page) {
                    bail!("the map stress ended with the window's page {page} unmapped");
                }
                exits += 1;
                cpus.next()?;
            }
        }
    }
}

#[cfg(test)]
mod tests;
