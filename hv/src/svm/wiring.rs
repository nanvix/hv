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
//! if the port refused it, for the root's run loop to log before hv stops (`log_refused`).

use core::cell::Cell;

use hv_guest::fetch::{CodeSegment, Fetched};
use hv_guest::regs::Regs;
use hv_hwspec::addr::GuestPhysAddr;
use hv_svm::cpu::Paging;
use hv_svm::fetch::{Partition, Port};
use hv_svm::processor::Reentry;
use hv_svm::processor::refused::{Cause, Refused};

use crate::exception::Bytes;
use crate::log::error;
use crate::root::fetch::{RootPort, Unread};
use crate::world::fetch::ChildPort;
use crate::{shootdown, stop, watchdog};

/// A read that the root's fetch port refused: the word's address, and why.
type UnreadWord = (GuestPhysAddr, Unread);

/// hv's wiring of a CPU's SVM runs, for the partition whose vCPU runs, `partition`, which hv's
/// glue sets before it runs a block of another partition.
#[allow(
    dead_code,
    reason = "the root's SVM instance builds each CPU's processor through `svm::processor`"
)]
pub struct Wiring {
    pub partition: u16,
    /// What the root's run knew of the exit with which it ended unsupported, with the fetch port's
    /// last read, if the port refused it (`Reentry::refused`).
    refused: Cell<Option<(Refused, Option<UnreadWord>)>>,
    /// The root's fetch port's last read since the run's last entry that it made again by itself,
    /// if the port refused it.
    unread: Cell<Option<UnreadWord>>,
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
        }
    }

    /// Logs what the root's run knew of the exit with which it ended unsupported, on the CPU with
    /// index `index`: the exit's line, and why (`hv_svm::processor::refused`), with the fetch port's
    /// last read, if the port refused it. A fetch that read a byte made that read, but one that read
    /// none may have read nothing at all, and the read may then be from before the exit, such as an
    /// earlier exit's fetch or the one for the step of the exit's own entry, which the line says.
    /// Then it fetches the bytes again (`refetch`), a moment later, and says whether they differ
    /// from the run's, if the run fetched them for the exit (`Refused::asked`): they do, through
    /// the same translation, where the platform below hv showed the fetch other bytes for a moment
    /// (docs/testing.md, "Wrong reads under nested WHPX"), or where the root wrote them meanwhile.
    /// Where the port refuses the re-read, it says why. Some runs keep no record of the exit, which
    /// the line says too: one that VMRUN's checks refused, one whose exit broke the bound on the
    /// VP's IA32_SPEC_CTRL or hv's bits of CR0 and CR4, and one that refused a pending debug
    /// exception. It changes no state but the port's last read (`unread`), which it clears before
    /// the re-read.
    pub fn log_refused(&self, index: usize) {
        let Some((refused, unread)) = self.refused.get() else {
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
        // The re-read's own refusal, if the port refuses it, is then the port's last read.
        self.unread.set(None);
        let again = match self.refetch(&refused) {
            Ok(again) => again,
            Err(why) => {
                error!("root vCPU {index}: the fetch isn't read again: {why}");
                return;
            }
        };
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
    }

    /// The fetch of the record `r`'s exit again: through this wiring's port, at the root's identity
    /// NPT, and hv-guest's walk, with this processor's paging features (`Paging::read`, which the
    /// runner's fetch takes too), from the registers that the record holds, at the CPL of CS's RPL,
    /// which is the CPL in protected mode. Only in 64-bit mode, EFER.LMA with CS.L, where CS is
    /// flat: elsewhere the fetch would need CS's base and limit, which the record doesn't hold. And
    /// only while the wiring is the root's, whose port reads at the root's identity NPT.
    fn refetch(&self, r: &Refused) -> Result<Fetched, &'static str> {
        if self.partition != hv_vp::shootdown::ROOT {
            return Err("the wiring isn't the root's");
        }
        // EFER.LMA.
        if !r.long || r.efer & (1 << 10) == 0 {
            return Err("the exit isn't in 64-bit mode");
        }
        let root = RootPort::nested_root().ok_or("hv hasn't built the root's tables")?;
        let paging = Paging::read();
        let regs = Regs {
            cr0: r.cr0,
            cr3: r.cr3,
            cr4: r.cr4,
            efer: r.efer,
            pdptes: [0; 4],
            pkru: 0,
            pkrs: 0,
        };
        let cs = CodeSegment {
            base: 0,
            limit: u32::MAX,
            long: true,
            default_big: false,
        };
        let mem = Partition { port: self, root };
        Ok(hv_guest::fetch::fetch(
            &mem,
            paging.features(),
            &regs,
            &cs,
            r.rip,
            r.cs & 3 == 3,
        ))
    }
}

impl Port for Wiring {
    /// The memory of the partition whose blocks run (`partition`): the root's where the root's
    /// block runs, through `RootPort`, which reads only at the root's identity NPT's root and gives
    /// no word elsewhere, and says why it refuses a word, which the wiring keeps until the next
    /// read (`unread`); and a child's while DispatchVp runs one of the child's VPs
    /// (`Backend::wire`), through `ChildPort`, at the nested root of the block that runs.
    fn read_u64(&self, root: u64, gpa: GuestPhysAddr) -> Option<u64> {
        if self.partition == hv_vp::shootdown::ROOT {
            let word = RootPort.read(root, gpa);
            self.unread.set(word.err().map(|why| (gpa, why)));
            word.ok()
        } else {
            // SAFETY: hv's glue sets a child's partition only for the dispatch of one of the
            // child's VPs on this CPU (`Backend::wire`), and the processor reads at the nested
            // root of the block that it runs: the VP's, which is the root of the partition's NPT,
            // as DispatchVp's glue gives the VP's control block.
            unsafe { ChildPort.read_u64(root, gpa) }
        }
    }
}

impl Reentry for Wiring {
    /// The run loop's work before an entry, the root's or DispatchVp's for a child, but for what
    /// reaches the gate, which the trampoline then checks: hv is back in hv for the partition (the
    /// watchdog), which the CPU publishes before it checks what it caches of it
    /// (`shootdown::reenter`, which keeps the nested root that the run's own entry handed), and hv
    /// may be stopping. Returns false where the partition is closing, so that `enter` returns hv's
    /// NMI and the loop handles the closed partition as it does before its own entries. The fetch
    /// port's reads before it were for earlier exits.
    fn reenter(&mut self) -> bool {
        self.unread.set(None);
        watchdog::enter();
        watchdog::check();
        if !shootdown::reenter(self.partition) {
            return false;
        }
        stop::park_if_stopping();
        watchdog::leave();
        true
    }

    /// Keeps the root's `r` for `log_refused`, with the fetch port's last read, if the port refused
    /// it. A child's unsupported exit ends its dispatch, which reports it.
    fn refused(&self, r: &Refused) {
        if self.partition == hv_vp::shootdown::ROOT {
            self.refused.set(Some((*r, self.unread.get())));
        }
    }
}
