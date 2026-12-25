// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's wiring of a CPU's SVM runs (`hv_svm::processor::Runner`; docs/architecture/svm-backend.md,
//! "hv's wiring"): the memory that hv-svm's instruction fetch reads, the root's or, while
//! DispatchVp runs one of a child's VPs, the child's, by the partition whose block runs, and the
//! work that hv does before each VMRUN that `Processor::enter` makes again by itself, after an exit
//! that hv-svm handled without returning to hv: the same work that the root's run loop, or
//! DispatchVp's, does before each of its entries.
//!
//! It also keeps what the root's run knew of an exit with which it ended unsupported
//! (`Reentry::refused`), which a put-back leaves nothing of, with the root's fetch port's last read,
//! if the port refused it, and the port's last reads (`READS`), for the root's run loop to log
//! before hv stops (`log_refused`).

use core::cell::Cell;
use core::fmt;

use hv_guest::access::{Access, AccessKind, permitted};
use hv_guest::fetch::{CodeSegment, Fetched, MAX_INSTRUCTION_LEN};
use hv_guest::memo::{Memo, RawReader};
use hv_guest::regs::Regs;
use hv_guest::translate::{self, Mapping};
use hv_guest::translation::Fault;
use hv_hwspec::addr::GuestPhysAddr;
use hv_paging::npt::Npt;
use hv_svm::cpu::{Cpu, Paging};
use hv_svm::fetch::Port;
use hv_svm::processor::Reentry;
use hv_svm::processor::refused::{Cause, Refusal, Refused};
use hv_virt::flush::{Loan, Refreshed};
use vstd::prelude::Tracked;

use crate::exception::Bytes;
use crate::log::error;
use crate::root::fetch::{RootPort, Unread};
use crate::world::fetch::ChildPort;
use crate::{shootdown, stop, watchdog};

/// A read that the root's fetch port refused: the word's address, and why.
type UnreadWord = (GuestPhysAddr, Unread);

/// A read through the root's fetch port: the word's address, and the word, or why the port refused
/// it.
type Read = (GuestPhysAddr, Result<u64, Unread>);

/// How many of the root's fetch port's last reads the wiring keeps: more than one fetch makes,
/// which walks at most two pages, through at most 5 levels each, and reads a word for each of its
/// at most 15 bytes.
const READS: usize = 32;

/// The root's fetch port's last reads, oldest first: `reads[..len]`.
#[derive(Clone, Copy)]
struct Kept {
    reads: [Read; READS],
    len: usize,
}

impl Kept {
    fn reads(&self) -> &[Read] {
        &self.reads[..self.len]
    }
}

/// hv's wiring of a CPU's SVM runs, for the partition whose vCPU runs, `partition`, which hv's
/// glue sets before it runs a block of another partition.
#[allow(
    dead_code,
    reason = "the root's SVM instance builds each CPU's processor through `svm::processor`"
)]
pub struct Wiring {
    pub partition: u16,
    /// What the root's run knew of the exit with which it ended unsupported, with the fetch port's
    /// last read, if the port refused it, and its last reads (`Reentry::refused`).
    refused: Cell<Option<(Refused, Option<UnreadWord>, Kept)>>,
    /// The root's fetch port's last read since the run's last entry that it made again by itself,
    /// if the port refused it.
    unread: Cell<Option<UnreadWord>>,
    /// The root's fetch port's last `READS` reads, a ring, and how many it has made, whose
    /// remainder by `READS` is the ring's next slot.
    reads: [Cell<Read>; READS],
    next: Cell<usize>,
}

#[allow(
    dead_code,
    reason = "the root's SVM instance builds each CPU's processor through `svm::processor`"
)]
impl Wiring {
    /// The wiring of the root's runs.
    pub const fn root() -> Self {
        Self {
            partition: hv_vp::shootdown::ROOT,
            refused: Cell::new(None),
            unread: Cell::new(None),
            reads: [const { Cell::new((0, Ok(0))) }; READS],
            next: Cell::new(0),
        }
    }

    /// The root's fetch port's last reads, oldest first.
    fn last_reads(&self) -> Kept {
        let next = self.next.get();
        let len = next.min(READS);
        let first = next.wrapping_sub(len);
        Kept {
            reads: core::array::from_fn(|k| self.reads[first.wrapping_add(k) % READS].get()),
            len,
        }
    }

    /// Logs what the root's run knew of the exit with which it ended unsupported, on the CPU with
    /// index `index`: the exit's line, and why (`hv_svm::processor::refused`), with the fetch port's
    /// last read, if the port refused it. A fetch that read a byte made that read, but one that read
    /// none may have read nothing at all, and the read may then be from before the exit, such as an
    /// earlier exit's fetch or the one for the step of the exit's own entry, which the line says.
    /// Where the run fetched the bytes at RIP for the exit (`Refused::asked`), it then logs RIP's
    /// guest-physical address as that fetch found it, and the fetch's reads, in order, which are
    /// the last of the port's reads that the record kept (`own_reads`, `log_reads`). Then it
    /// fetches the bytes again (`refetch`), a moment later, says whether they differ from the
    /// run's, and logs that fetch's address and reads too, from where its reads began in the ring.
    /// The bytes differ, through the same translation, where the platform below hv showed the fetch
    /// other bytes for a moment (docs/testing.md, "Wrong reads under nested WHPX"), or where the
    /// root wrote them meanwhile. Where the port refuses the re-read, it says why, and where hv
    /// doesn't fetch again, it logs the port's last reads as they are. Some runs keep no record of
    /// the exit, which the line says too: one that VMRUN's checks refused, one whose exit broke the
    /// bound on the VP's IA32_SPEC_CTRL or hv's bits of CR0 and CR4, and one that refused a pending
    /// debug exception. It changes no state but the port's last reads (`unread`, which it clears
    /// before the re-read, and `reads`).
    pub fn log_refused(&self, index: usize) {
        let Some((refused, unread, kept)) = self.refused.get() else {
            error!("root vCPU {index}: the run kept no record of the exit");
            return;
        };
        error!("root vCPU {index}: {refused}");
        error!("root vCPU {index}: {}", Cause(refused));
        if let Some((gpa, why)) = unread {
            let whose = if refused.fetched.len > 0 {
                ""
            } else {
                ", maybe from before this exit,"
            };
            error!(
                "root vCPU {index}: the fetch port refused its last read{whose} at {gpa:#x}: {why}"
            );
        }
        let view = match view(&refused) {
            Ok(view) => view,
            Err(why) => {
                error!("root vCPU {index}: the fetch isn't read again: {why}");
                error!(
                    "root vCPU {index}: the fetch port's last reads: {}",
                    Listed(kept.reads())
                );
                return;
            }
        };
        if refused.asked {
            match own_reads(kept.reads(), &view, refused.rip, &refused.fetched) {
                Some(own) => log_reads(
                    index,
                    "the run's fetch",
                    &view,
                    refused.rip,
                    own,
                    &refused.fetched,
                ),
                None => error!(
                    "root vCPU {index}: the run's fetch isn't among the fetch port's last reads: \
                     {}",
                    Listed(kept.reads())
                ),
            }
        }
        // The re-read's own refusal, if the port refuses it, is then the port's last read.
        self.unread.set(None);
        let start = self.next.get();
        let again = match self.refetch(&view, refused.rip) {
            Ok(again) => again,
            Err(why) => {
                error!("root vCPU {index}: the fetch isn't read again: {why}");
                return;
            }
        };
        let made = self.next.get().wrapping_sub(start);
        let after = &again.bytes[..again.len];
        let verdict = if !refused.asked {
            "no first fetch to compare: the exit didn't ask for them"
        } else if refused.fetched.bytes[..refused.fetched.len] == *after {
            "the same"
        } else {
            "they differ"
        };
        error!(
            "root vCPU {index}: the bytes at RIP a moment later: {} ({verdict})",
            Bytes(after)
        );
        if let Some((gpa, why)) = self.unread.get() {
            error!(
                "root vCPU {index}: the fetch port refused the re-read's last read at {gpa:#x}: \
                 {why}"
            );
        }
        let kept = self.last_reads();
        let own = &kept.reads()[kept.len.saturating_sub(made)..];
        log_reads(index, "the re-read", &view, refused.rip, own, &again);
    }

    /// The fetch at `rip` again, as `v` takes it: through this wiring's port, at the root's
    /// identity NPT, and hv-guest's fetch through a new memo, as the run's. Only while the wiring
    /// is the root's, whose port reads at that NPT.
    fn refetch(&self, v: &View, rip: u64) -> Result<Fetched, &'static str> {
        if self.partition != hv_vp::shootdown::ROOT {
            return Err("the wiring isn't the root's");
        }
        let root = RootPort::nested_root().ok_or("hv hasn't built the root's tables")?;
        Ok(hv_guest::memo::fetch(
            &Reread { wiring: self, root },
            &mut Memo::new(),
            v.paging.features(),
            &v.regs,
            &v.cs,
            rip,
            v.cpl3,
        ))
    }
}

/// What a fetch of an exit's instruction takes (`view`).
struct View {
    paging: Paging,
    regs: Regs,
    cs: CodeSegment,
    cpl3: bool,
}

/// What the run's fetch for the record `r`'s exit took: this processor's paging features
/// (`Paging::read`, which the runner's fetch takes too), the registers that the record holds, and
/// the CPL of CS's RPL, which is the CPL in protected mode. Only in 64-bit mode, EFER.LMA with
/// CS.L, where CS is flat: elsewhere the fetch would need CS's base and limit, which the record
/// doesn't hold. And not where the state after the exit failed the entry checks
/// (`Refusal::Checks`), since the record's registers are then that state's, which may not be those
/// that the fetch took.
fn view(r: &Refused) -> Result<View, &'static str> {
    // EFER.LMA.
    if !r.long || r.efer & (1 << 10) == 0 {
        return Err("the exit isn't in 64-bit mode");
    }
    if r.why == Refusal::Checks {
        return Err(
            "the state after the exit failed the entry checks, so its registers may not \
                    be those that the fetch took",
        );
    }
    Ok(View {
        paging: Paging::read(),
        regs: Regs {
            cr0: r.cr0,
            cr3: r.cr3,
            cr4: r.cr4,
            efer: r.efer,
            pdptes: [0; 4],
            pkru: 0,
            pkrs: 0,
        },
        cs: CodeSegment {
            base: 0,
            limit: u32::MAX,
            long: true,
            default_big: false,
        },
        cpl3: r.cs & 3 == 3,
    })
}

/// The reads at the end of `reads` that the fetch at `rip`, as `v` takes it, made, and which gave
/// `fetched`: the shortest run at their end that hv-guest's fetch through a new memo, replayed
/// over it in order (`Replay`), makes whole and gets `fetched` from. A fetch makes its reads in an
/// order that the words it reads set, from its walk's top entry, so a run that one makes whole is
/// one fetch's reads. A fetch that crosses into the next page walks again, reading only the words
/// that its memo doesn't hold; the run of that second walk alone, where it fails, may replay whole
/// but gets no bytes, while the fetch got some before it crossed, so the bytes rule it out.
fn own_reads<'a>(reads: &'a [Read], v: &View, rip: u64, fetched: &Fetched) -> Option<&'a [Read]> {
    (0..=reads.len()).rev().map(|k| &reads[k..]).find(|own| {
        let replay = Replay::new(own);
        let features = v.paging.features();
        let again = hv_guest::memo::fetch(
            &replay,
            &mut Memo::new(),
            features,
            &v.regs,
            &v.cs,
            rip,
            v.cpl3,
        );
        replay.whole() && again == *fetched
    })
}

/// Logs, as `what`, the fetch at `rip` that made the reads `own`, in order, and gave `fetched`:
/// RIP's guest-physical address, from hv-guest's walk over the words that hv-guest's fetch,
/// replayed over the reads (`Replay`), loaded into its memo, or why the walk has none, and whether
/// the translation denies the fetch, as hv-guest's fetch checks it, or, where the fetch stopped at
/// the next page, whether that page's does; and the reads, in order. The fetch reads each word
/// once, so a word that changed within it doesn't show in them. Where hv-guest's fetch, replayed
/// over the reads, doesn't make them all or gives other bytes than `fetched`, it says so.
fn log_reads(index: usize, what: &str, v: &View, rip: u64, own: &[Read], fetched: &Fetched) {
    let features = v.paging.features();
    let replay = Replay::new(own);
    let mut memo = Memo::new();
    let again = hv_guest::memo::fetch(&replay, &mut memo, features, &v.regs, &v.cs, rip, v.cpl3);
    let walk = translate::walk(&memo, features, &v.regs, rip);
    let access = Access {
        kind: AccessKind::Execute,
        cpl3: v.cpl3,
        implicit: false,
        ac: false,
    };
    let denied = |walk: Result<Mapping, Fault>| match walk {
        Ok(Mapping::Paged(t)) => !permitted(features, &v.regs, &t, &access),
        _ => false,
    };
    // A fetch that stopped at a page's start may have stopped at that page's walk, whose words its
    // memo holds.
    let next = rip.wrapping_add(fetched.len as u64);
    let next_denied = fetched.len > 0
        && fetched.len < MAX_INSTRUCTION_LEN
        && next & 0xfff == 0
        && denied(translate::walk(&memo, features, &v.regs, next));
    let denies = if denied(walk) {
        ", whose translation denies the fetch"
    } else if next_denied {
        "; the next page's translation denies the fetch"
    } else {
        ""
    };
    let at = Rip(walk, rip);
    error!(
        "root vCPU {index}: {what}: {at}{denies}; its reads: {}",
        Listed(own)
    );
    if !replay.whole() || again != *fetched {
        error!(
            "root vCPU {index}: {what}: hv-guest's fetch over those reads gives {}",
            Bytes(&again.bytes[..again.len])
        );
    }
}

/// Where hv-guest's walk of RIP `.1` took it, `.0`, for hv's log.
struct Rip(Result<Mapping, Fault>, u64);

impl fmt::Display for Rip {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rip = self.1;
        match self.0 {
            Ok(Mapping::Paged(t)) => {
                let gpa = t.page | (rip & ((1 << t.size.shift()) - 1));
                write!(f, "RIP's guest-physical address {gpa:#x}")
            }
            Ok(Mapping::Unpaged(gpa)) => write!(f, "RIP's guest-physical address {gpa:#x}"),
            Err(Fault::NotPresent) => f.write_str("RIP doesn't translate: an entry isn't present"),
            Err(Fault::ReservedBit) => {
                f.write_str("RIP doesn't translate: an entry sets a reserved bit")
            }
            Err(Fault::NonCanonical) => f.write_str("RIP isn't canonical"),
            Err(Fault::Denied) => f.write_str("RIP's translation denies the fetch"),
            Err(Fault::Unreadable(gpa)) => {
                write!(f, "RIP doesn't translate: the entry at {gpa:#x} isn't read")
            }
        }
    }
}

/// A fetch's reads, `reads`, in order, as guest-physical memory that gives them back in that
/// order: each read asked of it takes the next one, which must be at the address asked, and gives
/// its word, or nothing where the port refused it. A read at another address, or past the last,
/// gives nothing, and so does every read after it: the replay is then off its reads (`whole`).
/// hv-guest's fetch through a memo makes its reads in an order that the words it reads set, so a
/// fetch over the reads that a fetch made makes all of them, in order, and gives the same bytes.
/// A `RawReader` promises nothing about the words it gives, so the replay meets its contract; what
/// it shows rests on hv-guest's code, its order of reads; it's for hv's log alone.
struct Replay<'a> {
    reads: &'a [Read],
    next: Cell<usize>,
    off: Cell<bool>,
}

impl<'a> Replay<'a> {
    fn new(reads: &'a [Read]) -> Self {
        Self {
            reads,
            next: Cell::new(0),
            off: Cell::new(false),
        }
    }

    /// Whether the reads asked of the replay were exactly its reads, all of them, in order.
    fn whole(&self) -> bool {
        !self.off.get() && self.next.get() == self.reads.len()
    }
}

impl RawReader for Replay<'_> {
    fn read(&self, gpa: GuestPhysAddr) -> Option<u64> {
        let k = self.next.get();
        match self.reads.get(k) {
            Some(&(at, word)) if at == gpa && !self.off.get() => {
                self.next.set(k + 1);
                word.ok()
            }
            _ => {
                self.off.set(true);
                None
            }
        }
    }
}

/// Reads, in order, for hv's log: `address: word`, with ` (xN)` for N reads of one word in a row,
/// or `address: refused, why`; or `none`.
struct Listed<'a>(&'a [Read]);

impl fmt::Display for Listed<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            return f.write_str("none");
        }
        let mut k = 0;
        while let Some(&(gpa, read)) = self.0.get(k) {
            let same = |&(at, r): &Read| at == gpa && matches!((r, read), (Ok(a), Ok(b)) if a == b);
            let n = 1 + self.0[k + 1..].iter().take_while(|r| same(r)).count();
            if k > 0 {
                f.write_str("; ")?;
            }
            match read {
                Ok(word) => write!(f, "{gpa:#x}: {word:#x}")?,
                Err(why) => write!(f, "{gpa:#x}: refused, {why}")?,
            }
            if n > 1 {
                write!(f, " (x{n})")?;
            }
            k += n;
        }
        Ok(())
    }
}

/// The port's words at nested root `root`, for `Wiring::refetch`, which has no `Cpu` at hand.
struct Reread<'a> {
    wiring: &'a Wiring,
    root: u64,
}

impl RawReader for Reread<'_> {
    fn read(&self, gpa: GuestPhysAddr) -> Option<u64> {
        self.wiring.read_word(self.root, gpa)
    }
}

impl Port for Wiring {
    fn read_u64(&self, root: u64, gpa: GuestPhysAddr, _: &Cpu) -> Option<u64> {
        self.read_word(root, gpa)
    }
}

impl Wiring {
    /// The memory of the partition whose blocks run (`partition`): the root's where the root's
    /// block runs, through `RootPort`, which reads only at the root's identity NPT's root and gives
    /// no word elsewhere, and says why it refuses a word, which the wiring keeps until the next
    /// read (`unread`), and keeps each read in its ring of the last ones (`reads`); and a child's
    /// while DispatchVp runs one of the child's VPs (`Backend::wire`), through `ChildPort`, at the
    /// nested root of the block that runs.
    fn read_word(&self, root: u64, gpa: GuestPhysAddr) -> Option<u64> {
        if self.partition == hv_vp::shootdown::ROOT {
            let word = RootPort.read(root, gpa);
            self.unread.set(word.err().map(|why| (gpa, why)));
            let next = self.next.get();
            self.reads[next % READS].set((gpa, word));
            self.next.set(next.wrapping_add(1));
            word.ok()
        } else {
            // SAFETY: hv's glue sets a child's partition only for the dispatch of one of the
            // child's VPs on this CPU (`Backend::wire`), and the processor reads at the nested
            // root of the block that it runs: the VP's, which is the root of the partition's NPT,
            // as DispatchVp's glue gives the VP's control block. This CPU publishes the partition
            // to the shootdown protocol before the runner starts (DispatchVp's `Host::refresh`),
            // and again before each later iteration of the run (`reenter`), so the reads for an
            // exit, and those before a VMRUN (the shadow step for an NMI window), follow it.
            unsafe { ChildPort.read_u64::<Npt>(root, gpa) }
        }
    }
}

impl Reentry for Wiring {
    /// The run loop's work before an entry, the root's or DispatchVp's for a child, but for what
    /// reaches the gate, which the trampoline then checks: hv is back in hv for the partition (the
    /// watchdog), which the CPU publishes before it checks what it caches of it
    /// (`shootdown::reenter`, which keeps the nested root that the run's own entry handed, the
    /// block's, and gives the check's token), and hv may be stopping. Returns none where the
    /// partition is closing, so that `enter` returns hv's NMI and the loop handles the closed
    /// partition as it does before its own entries. The fetch port's reads before it were for
    /// earlier exits or entries.
    fn reenter<'b>(&mut self, loan: &'b mut Loan<'_>) -> Option<Tracked<Refreshed<'b>>> {
        self.unread.set(None);
        watchdog::enter();
        watchdog::check();
        let check = shootdown::reenter(self.partition, loan)?;
        stop::park_if_stopping();
        watchdog::leave();
        Some(check)
    }

    /// Keeps the root's `r` for `log_refused`, with the fetch port's last read, if the port refused
    /// it, and its last reads, among which the newest are those of the run's fetch for the exit. A
    /// child's unsupported exit ends its dispatch, which reports it.
    fn refused(&self, r: &Refused) {
        if self.partition == hv_vp::shootdown::ROOT {
            self.refused
                .set(Some((*r, self.unread.get(), self.last_reads())));
        }
    }
}
