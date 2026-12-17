// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's wiring of a CPU's SVM runs (`hv_svm::processor::Runner`; docs/architecture/svm-backend.md,
//! "hv's wiring"): the memory that hv-svm's instruction fetch reads, the root's or, while
//! DispatchVp runs one of a child's VPs, the child's, by the partition whose block runs, and the
//! work that hv does before each VMRUN that `Processor::enter` makes again by itself, after an exit
//! that hv-svm handled without returning to hv: the same work that the root's run loop, or
//! DispatchVp's, does before each of its entries.

use hv_hwspec::addr::GuestPhysAddr;
use hv_svm::fetch::Port;
use hv_svm::processor::Reentry;

use crate::root::fetch::RootPort;
use crate::world::fetch::ChildPort;
use crate::{shootdown, stop, watchdog};

/// hv's wiring of a CPU's SVM runs, for the partition whose vCPU runs, `partition`, which hv's
/// glue sets before it runs a block of another partition.
#[allow(
    dead_code,
    reason = "the root's SVM instance builds each CPU's processor through `svm::processor`"
)]
pub struct Wiring {
    pub partition: u16,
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
        }
    }
}

impl Port for Wiring {
    /// The memory of the partition whose blocks run (`partition`): the root's where the root's
    /// block runs, through `RootPort`, which reads only at the root's identity NPT's root and gives
    /// no word elsewhere; and a child's while DispatchVp runs one of the child's VPs
    /// (`Backend::wire`), through `ChildPort`, at the nested root of the block that runs.
    fn read_u64(&self, root: u64, gpa: GuestPhysAddr) -> Option<u64> {
        if self.partition == hv_vp::shootdown::ROOT {
            RootPort.read_u64(root, gpa)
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
    /// NMI and the loop handles the closed partition as it does before its own entries.
    fn reenter(&mut self) -> bool {
        watchdog::enter();
        watchdog::check();
        if !shootdown::reenter(self.partition) {
            return false;
        }
        stop::park_if_stopping();
        watchdog::leave();
        true
    }
}
