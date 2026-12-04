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
/// The guest-physical address of the stop word, in the VM's memory, between its page tables and
/// the payload: the VMM sets it to 1 once its rounds are done.
pub const STOP: u64 = 0x8000;
/// The port that the payload writes once it has read and written every page of the window, so
/// that their translations are in use: the rounds start then.
pub const READY_PORT: u16 = 0xf5;
const PAGE_SIZE: usize = 0x1000;
const WORDS: usize = PAGE_SIZE / size_of::<u64>();
/// A sentinel's tag, in the bits that map-payload's counts never reach (map-payload's
/// `SENTINEL_TAG`); its low bits are the round.
const SENTINEL_TAG: u64 = 0x5e57_1e00_0000_0000;
/// How long a page stays unmapped, with its sentinel, before the VMM checks it: the payload, which
/// writes each page in turn, reaches it many times over.
const SETTLE: Duration = Duration::from_millis(2);

/// The window: its memory, which the VMM maps page by page, and which pages are mapped.
pub(crate) struct Window {
    memory: Memory,
    state: Mutex<State>,
    /// Signaled when the payload is ready, a page is mapped again, or the stress ends.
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
}

impl Window {
    /// Allocates the window, which [`Window::map`] maps into a partition. Its owner must drop the
    /// partition first.
    pub(crate) fn new() -> Result<Self> {
        Ok(Self {
            memory: Memory::new(WINDOW_PAGES * PAGE_SIZE, PAGE_SIZE)?,
            state: Mutex::new(State {
                ready: false,
                mapped: [true; WINDOW_PAGES],
                done: false,
                ended: false,
            }),
            changed: Condvar::new(),
        })
    }

    /// Maps each of the window's pages into `partition`, readable and writable.
    pub(crate) fn map(&self, partition: &Partition) -> Result<()> {
        (0..WINDOW_PAGES).try_for_each(|page| self.map_page(partition, page))
    }

    /// The first word of page `page`.
    fn page(&self, page: usize) -> *mut u64 {
        self.memory
            .ptr
            .as_ptr()
            .wrapping_add(page * PAGE_SIZE)
            .cast()
    }

    fn map_page(&self, partition: &Partition, page: usize) -> Result<()> {
        let gpa = WINDOW + (page * PAGE_SIZE) as u64;
        let flags = MapFlags {
            writable: true,
            executable: false,
        };
        // SAFETY: The window's memory outlives the partition: its owner drops the partition first
        // (`TestVm`'s fields drop in order, and `TestVm::build` makes the window before the
        // partition), and only raw pointers reach it.
        unsafe { partition.map_gpa_range(self.page(page).cast(), PAGE_SIZE, gpa, flags) }?;
        Ok(())
    }

    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Unmaps page `page`. It counts as unmapped before the call, so that the VP's thread waits
    /// at any exit that the unmap causes.
    fn unmap(&self, partition: &Partition, page: usize) -> Result<()> {
        self.state().mapped[page] = false;
        let gpa = WINDOW + (page * PAGE_SIZE) as u64;
        partition.unmap_gpa_range(gpa, PAGE_SIZE as u64)?;
        Ok(())
    }

    /// Maps page `page` again, and wakes the VP's thread if it waits for it.
    fn remap(&self, partition: &Partition, page: usize) -> Result<()> {
        self.map_page(partition, page)?;
        self.state().mapped[page] = true;
        self.changed.notify_all();
        Ok(())
    }

    /// Ends the stress: the VP's thread waits for no page from now on.
    fn end(&self) {
        self.state().ended = true;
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
    /// first.
    fn await_mapped(&self, page: usize) -> bool {
        let mut state = self.state();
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

/// The VM's stop word, which the stress's thread sets.
struct Stop(*mut u64);

// SAFETY: The stop word is in the VM's memory, which outlives the stress's threads; only raw
// pointers reach it.
unsafe impl Send for Stop {}

impl Stop {
    /// Sets the stop word, with a release store, so that a VMM thread that reads it atomically, as
    /// a test's fake run does, sees the stress's work before it.
    fn set(self) {
        // SAFETY: As for `Send`: the word is in the VM's memory, aligned, and the VMM accesses it
        // only atomically; the guest reads it, outside Rust's model.
        unsafe { AtomicU64::from_ptr(self.0) }.store(1, Ordering::Release);
    }
}

impl TestVm {
    /// Runs map-payload under the map stress, with its console output to `console`, and returns
    /// the payload's exit status: once the payload says that it's ready, `rounds` times, another
    /// thread unmaps a page of the window, checks that no write reaches it, and maps it back; then
    /// it sets the stop word, and the payload exits, after which the console gets a summary line.
    /// Fails if a write reached an unmapped page, or if the payload exits with status 0 before the
    /// rounds are done; the payload exits with status 2 if a read reached one. The VM needs its
    /// window ([`TestVm::with_window`]).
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
        let stop = Stop(memory.ptr.as_ptr().wrapping_add(STOP as usize).cast());
        let partition = &*partition;
        let (ran, churned) = thread::scope(|scope| {
            let churn = scope.spawn(move || {
                let churned = churn(partition, window, rounds);
                if matches!(churned, Ok(done) if done == rounds) {
                    window.finish();
                }
                stop.set();
                window.end();
                churned
            });
            let ran = run(vp, window, console);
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
/// write changed it, puts its contents back, and maps it again. Returns the rounds that it did.
fn churn(partition: &Partition, window: &Window, rounds: u32) -> Result<u32> {
    if !window.await_ready() {
        return Ok(0);
    }
    let mut saved = [0; WORDS];
    for round in 0..rounds {
        if window.state().ended {
            return Ok(round);
        }
        let page = round as usize % WINDOW_PAGES;
        window.unmap(partition, page)?;
        let sentinel = SENTINEL_TAG | u64::from(round);
        window.fill(page, &mut saved, sentinel);
        thread::sleep(SETTLE);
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
/// the VP's thread to the next CPU; the payload's write to [`READY_PORT`] starts the rounds.
fn run(vp: &mut Vp, window: &Window, console: &mut impl Write) -> Result<(u8, u64, bool, usize)> {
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
            Err(io) => {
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
