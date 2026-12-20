// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The checks of memory whose contents the probe knows. L1's text is compared with a copy that the
//! BSP made at boot, both by L1 and by L2, through the nested translation; the data pages hold
//! words that name their own GPAs, which L2 reads where it sees them, and L1 through its walk of
//! the NPT, whose entries it checks too, as it does those of the walk of L2's RIP at each exit.
//!
//! A word that reads otherwise is read again, with the value it should hold, at doubling delays
//! until the two agree: the side that changed back read wrong, and the delays bound how long it
//! did. A word that still differs after 100 ms counts as lasting, as a write would leave it.

use core::arch::asm;
use core::sync::atomic::Ordering::Relaxed;
use core::sync::atomic::{AtomicBool, AtomicU64};
use core::{array, fmt, ptr};

use crate::stats::{self, STATS};
use crate::svm::{self, DATA_GPA, DATA_PA, DATA_SIZE};
use crate::time::{self, Us};
use crate::{MAX_CPUS, boot, l2, say};

/// Where the copy of L1's text lies: RAM, past the image, that nothing else uses.
const COPY: u64 = 0x0200_0000;
/// How long the re-reads go on, in milliseconds.
const SETTLE_MS: u64 = 100;
/// How much of the data pages a round of L2's or of L1's reads.
const SLICE: u64 = 64 * 1024;

/// Whether CPU 1's L1, and CPU 2's L2, are yet to inject what `inject` asks for.
pub static INJECT: [AtomicBool; 2] = [const { AtomicBool::new(false) }; 2];
/// How far each CPU's L2 and L1 have read the data pages.
static READ: [[AtomicU64; 2]; MAX_CPUS] =
    [const { [AtomicU64::new(0), AtomicU64::new(0)] }; MAX_CPUS];

/// Who checks: L1, which reports what it finds, or L2, which hands it to L1.
#[derive(Clone, Copy, PartialEq)]
pub enum View {
    L1,
    L2,
}

unsafe extern "C" {
    static __text_start: u8;
    static __text_end: u8;
}

/// L1's text: its first word, and how many it holds.
fn text_words() -> (*const u64, usize) {
    let (start, end) = (&raw const __text_start, &raw const __text_end);
    (start.cast(), (end as usize - start as usize) / 8)
}

/// Where the copy holds the text's byte at `address`, if the text holds it.
pub fn copy_of(address: u64) -> Option<u64> {
    let (start, words) = text_words();
    let offset = address.checked_sub(start as u64)?;
    (offset < 8 * words as u64).then_some(COPY + offset)
}

/// Word `index` at `base`, read with one MOV. The compiler can't skip it or merge it with another
/// read, and an aligned MOV is atomic, as the self-test's write is, so the two can't race.
fn word(base: *const u64, index: usize) -> u64 {
    let value: u64;
    // SAFETY: the callers' bases are the text, its copy, the data pages, where L1 or L2 sees them,
    // and the entries of L1's and the NPT's tables, RAM that the page tables map, and `index` stays
    // within them. The MOV only reads.
    unsafe {
        asm!("mov {}, qword ptr [{}]", out(reg) value, in(reg) base.wrapping_add(index),
            options(nostack, preserves_flags, readonly));
    }
    value
}

/// Writes `value` to the word at `target` with one MOV, which the checks' reads can't race.
fn write(target: *mut u64, value: u64) {
    // SAFETY: the only caller's target is a word of the copy, which only the checks read.
    unsafe {
        asm!("mov qword ptr [{}], {}", in(reg) target, in(reg) value,
            options(nostack, preserves_flags));
    }
}

/// The copy's word `index`.
fn copied(index: usize) -> u64 {
    word(COPY as *const u64, index)
}

/// Copies the text, until the copy reads back the same. A copy that reads back otherwise is a wrong
/// read too, which fails the run.
pub fn init() {
    let (text, words) = text_words();
    loop {
        // SAFETY: the copy lies in RAM that nothing else uses, and holds as many words as the text.
        unsafe { ptr::copy_nonoverlapping(text, COPY as *mut u64, words) };
        if first_miss(text, &copied, 0, words).is_none() {
            return;
        }
        stats::found();
        say!("wrr: the text's copy differs from the text at boot: copying again");
    }
}

/// A word that read otherwise: its index, its value as read, the one it should hold, and when.
struct Miss {
    index: usize,
    read: u64,
    want: u64,
    at: u64,
}

/// The first of `words` words at `live`, from `from` on, that doesn't read as `want` says.
fn first_miss(
    live: *const u64,
    want: &dyn Fn(usize) -> u64,
    from: usize,
    words: usize,
) -> Option<Miss> {
    for index in from..words {
        let (read, want) = (word(live, index), want(index));
        if read != want {
            let at = time::rdtsc();
            return Some(Miss {
                index,
                read,
                want,
                at,
            });
        }
    }
    None
}

/// Compares `words` words at `live` with what `want` says they hold, and reports each one that
/// differs, from `view`.
fn compare(
    view: View,
    cpu: usize,
    name: &'static str,
    live: *const u64,
    want: &dyn Fn(usize) -> u64,
    words: usize,
) {
    let mut from = 0;
    while let Some(miss) = first_miss(live, want, from, words) {
        stats::found();
        let mismatch = settle(cpu, name, live, want, &miss);
        // Counts the words compared so far, as the run may end before the rest are.
        STATS[cpu]
            .words
            .fetch_add((miss.index + 1 - from) as u64, Relaxed);
        from = miss.index + 1;
        match view {
            View::L1 => {
                say!("wrr: mismatch {mismatch}");
                // Ticks, which stops the CPU or ends the run once its time is up: words that differ
                // for good, each re-read for SETTLE_MS, could otherwise put that off for minutes.
                // L2's reports reach L1's own ticks at the VMMCALLs that hand them over.
                stats::tick(cpu);
            }
            View::L2 => l2::hand_over(cpu, mismatch),
        }
    }
    STATS[cpu].words.fetch_add((words - from) as u64, Relaxed);
}

/// Compares L1's text with its copy once, as `view` reads them.
pub fn text(view: View, cpu: usize) {
    let (live, words) = text_words();
    let name = if view == View::L1 {
        "l1-text"
    } else {
        "l2-text"
    };
    compare(view, cpu, name, live, &copied, words);
    if view == View::L1 {
        STATS[cpu].passes.fetch_add(1, Relaxed);
    }
}

/// Where in the data pages `view`'s next round on CPU `cpu` reads, the CPUs starting apart.
fn next_slice(view: View, cpu: usize) -> u64 {
    let read = READ[cpu][view as usize].fetch_add(SLICE, Relaxed);
    (read + cpu as u64 * (DATA_SIZE / MAX_CPUS as u64)) % DATA_SIZE
}

/// L2's round of the data pages: 64 KiB of them, where it sees them.
pub fn data(cpu: usize) {
    let gpa = DATA_GPA + next_slice(View::L2, cpu);
    let want = |index: usize| svm::pattern(gpa + 8 * index as u64);
    compare(
        View::L2,
        cpu,
        "l2-data",
        gpa as *const u64,
        &want,
        (SLICE / 8) as usize,
    );
}

/// L1's round of the data pages: 64 KiB of them, each page through L1's walk of the NPT, at the
/// address where the walk puts it.
pub fn npt(cpu: usize) {
    let start = next_slice(View::L1, cpu);
    for offset in (start..start + SLICE).step_by(4096) {
        let gpa = DATA_GPA + offset;
        walk(cpu, gpa);
        let want = |index: usize| svm::pattern(gpa + 8 * index as u64);
        compare(
            View::L1,
            cpu,
            "npt-data",
            (DATA_PA + offset) as *const u64,
            &want,
            512,
        );
    }
}

/// L1's walk of the NPT for `gpa`: each entry, against the one that L1 built.
fn walk(cpu: usize, gpa: u64) {
    let (entries, levels) = svm::npt_walk(gpa);
    for &(address, value) in &entries[..levels] {
        compare(
            View::L1,
            cpu,
            "npt-entry",
            address as *const u64,
            &|_| value,
            1,
        );
    }
}

/// L1's fetch of the instruction at L2's RIP, as hv's fetches the root's at an exit: a walk of L2's
/// page tables, L1's own, whose entries it reads through its walk of the NPT, then the two words
/// that hold RIP's first bytes through it, each against what it should hold.
pub fn fetch(cpu: usize, rip: u64) {
    for (address, value) in boot::walk(rip) {
        walk(cpu, address);
        compare(
            View::L1,
            cpu,
            "pt-entry",
            address as *const u64,
            &|_| value,
            1,
        );
    }
    walk(cpu, rip);
    let base = rip & !7;
    if let Some(copy) = copy_of(base) {
        let want = |index: usize| word(copy as *const u64, index);
        compare(View::L1, cpu, "l2-rip", base as *const u64, &want, 2);
    }
}

/// The self-test that `inject` on the command line asks for, once, 2 seconds in. On CPU 1, L1 has a
/// word of the text's copy hold other bytes for 20 milliseconds, longer than a round of the checks
/// takes under TCG, which the checks of the other CPUs, and their L2s, report as the copy's wrong
/// read, and then takes a UD2, which the exception's report shows. On CPU 2, L2 takes a UD2, which
/// L1 reports as an exit.
pub fn inject(view: View, cpu: usize) {
    if cpu != 1 + view as usize || !INJECT[view as usize].swap(false, Relaxed) {
        return;
    }
    time::wait(time::ms(2000));
    let target = (COPY as *mut u64).wrapping_add(64);
    if view == View::L1 {
        let value = word(target, 0);
        write(target, !value);
        time::wait(time::ms(20));
        write(target, value);
    }
    // SAFETY: L1's UD2 starts its CPU's checks again, and L2's exits to L1.
    unsafe { asm!("ud2", options(nomem, nostack)) };
}

/// What the re-reads of a word that read otherwise found.
pub struct Settled {
    /// Which read was wrong: the `live` one if the word came back to the value that it should hold,
    /// the `copy` one if that value came back to the word's, `both` if they met elsewhere, or none
    /// yet, `lasting`, if they still differed after SETTLE_MS, as a write would leave them.
    wrong: &'static str,
    /// When they last differed, and the last re-read, in ticks after the first read.
    until: u64,
    after: u64,
    /// The word and the value that it should hold at the last re-read.
    now: [u64; 2],
}

impl fmt::Display for Settled {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let (wrong, until, after) = (self.wrong, Us(self.until), Us(self.after));
        let (now, want) = (Hex([self.now[0]]), Hex([self.now[1]]));
        write!(
            f,
            "wrong={wrong} wrong-until-us={until} last-us={after} last={now} last-want={want}"
        )
    }
}

/// A word that read otherwise, where, and what its re-reads found.
pub struct Mismatch {
    cpu: usize,
    name: &'static str,
    address: u64,
    read: u64,
    want: u64,
    line_start: u64,
    line: [u64; 8],
    differ: usize,
    settled: Settled,
}

impl fmt::Display for Mismatch {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let (cpu, name, address) = (self.cpu, self.name, self.address);
        let (read, want) = (Hex([self.read]), Hex([self.want]));
        write!(
            f,
            "cpu={cpu} in={name} at={address:#x} read={read} want={want} "
        )?;
        let (start, line, differ) = (self.line_start, Hex(self.line), self.differ);
        write!(f, "line@{start:#x}={line} differ={differ} {}", self.settled)
    }
}

/// Reads the 64-byte line that holds `miss`'s word at once, then the word and the value that it
/// should hold again, at doubling delays, until they agree or SETTLE_MS has passed, and counts and
/// returns what it read.
fn settle(
    cpu: usize,
    name: &'static str,
    live: *const u64,
    want: &dyn Fn(usize) -> u64,
    miss: &Miss,
) -> Mismatch {
    let first = miss.index & !7;
    let line: [u64; 8] = array::from_fn(|i| word(live, first + i));
    let differ = (0..8).filter(|&i| line[i] != want(first + i)).count();
    let budget = time::ms(SETTLE_MS);
    let (mut delay, mut until) = (256, 0);
    let settled = loop {
        let now = [word(live, miss.index), want(miss.index)];
        let after = time::rdtsc() - miss.at;
        if now[0] != now[1] {
            until = after;
            if after < budget {
                // The last wait ends at the budget, so a word that still differs then is lasting.
                time::wait(delay.min(budget - after));
                delay *= 2;
                continue;
            }
        }
        let wrong = match now {
            [read, want] if read != want => "lasting",
            [read, _] if read == miss.want => "live",
            [read, _] if read == miss.read => "copy",
            _ => "both",
        };
        break Settled {
            wrong,
            until,
            after,
            now,
        };
    };
    let lasting = settled.wrong == "lasting";
    let count = if lasting {
        &STATS[cpu].lasting
    } else {
        &STATS[cpu].transient
    };
    count.fetch_add(1, Relaxed);
    let address = live as u64 + 8 * miss.index as u64;
    let line_start = live as u64 + 8 * first as u64;
    let (read, want) = (miss.read, miss.want);
    Mismatch {
        cpu,
        name,
        address,
        read,
        want,
        line_start,
        line,
        differ,
        settled,
    }
}

/// Words' bytes, in memory's order.
struct Hex<const N: usize>([u64; N]);

impl<const N: usize> fmt::Display for Hex<N> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let bytes = self.0.iter().flat_map(|word| word.to_le_bytes());
        bytes
            .into_iter()
            .try_for_each(|byte| write!(f, "{byte:02x}"))
    }
}
