// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root partition (docs/architecture/root-partition.md; PLAN §4.3, §9.4 `root-vmx`). At boot,
//! the bootstrap processor builds the root's identity EPT and its MTRRs (`ept`), and once the APs
//! are online, it publishes what the root's vCPUs share (`share`): the EPT, the root's intercept
//! filter, and the platform's part of the root's policies (`policy`). Each root vCPU's exits use
//! the CPU's own operations (`platform`).

mod ept;
#[allow(
    dead_code,
    reason = "the root's run loop, in the next change, runs the root's exits"
)]
mod platform;
#[allow(
    dead_code,
    reason = "the root's run loop, in the next change, sets each CPU's policies"
)]
mod policy;

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, Ordering};

use hv_boot::regions::Region as MapRegion;
use hv_ept::root::RootEpt;
use hv_mm::table::FrameTable;
use hv_paging::mem::DirectMem;
use hv_partition::root::mtrr::Mtrrs;
use hv_partition::root::{io, msr};
use hv_smp::lock::{TicketLock, Unconstrained};
use hv_virt::caps::Caps;
use hv_virt::filter::FilterPolicy;
use hv_vmx::filter::{Bitmaps, Filter};

pub use policy::{Facts, io as io_policy};

use crate::log::info;
use crate::vmx;

/// The root's identity EPT and its MTRRs, from boot on (`build`). Deposits and the root's MTRR
/// writes change the EPT once the partition manager holds it.
static EPT: TicketLock<Option<RootEpt<DirectMem>>, Unconstrained> = TicketLock::new(None);
static MTRRS: TicketLock<Option<Mtrrs>, Unconstrained> = TicketLock::new(None);

/// The bitmaps of the root's intercept filter, which the bootstrap processor fills once.
static mut BITMAPS: Bitmaps = Bitmaps {
    io: [0; 1024],
    msr: [0; 512],
};

/// What the root's vCPUs share: written once (`claimed`), then `published`, as `None` if hv runs
/// no root.
struct Shared {
    claimed: AtomicBool,
    published: AtomicBool,
    record: UnsafeCell<Option<Record>>,
}

/// The root's identity EPT's root table, the capabilities that the CPUs share, the root's
/// intercept filter, and the platform's part of its policies.
#[derive(Clone, Copy)]
#[allow(
    dead_code,
    reason = "the root's run loop, in the next change, reads it"
)]
struct Record {
    ept: u64,
    caps: Caps,
    filter: Filter,
    facts: Facts,
}

// SAFETY: only the call to `share` that claims the record writes it, before it publishes it, and
// `shared` reads it only once it's published.
unsafe impl Sync for Shared {}

static SHARED: Shared = Shared {
    claimed: AtomicBool::new(false),
    published: AtomicBool::new(false),
    record: UnsafeCell::new(None),
};

/// The MSR and port accesses of the root that exit: those that its MSR and port policies handle.
struct Intercepted(io::Config);

impl FilterPolicy for Intercepted {
    fn msr_exits(&self, msr: u32, write: bool) -> bool {
        msr::exits(msr, write)
    }

    fn port_exits(&self, port: u16) -> bool {
        io::exits(port, &self.0)
    }
}

/// Builds the root's identity EPT and its MTRRs from hv's frame `table` and the memory map's
/// `regions`, at boot, before the table moves into run time's frames. Returns the EPT's root, or
/// `None` if the processor lacks what hv needs from VMX, which leaves hv no root to run.
pub fn build(table: &FrameTable, regions: &[MapRegion]) -> Option<u64> {
    let (built, mtrrs) = ept::build(table, regions)?;
    let root = built.root();
    let mut guard = EPT.lock();
    *guard.get_mut() = Some(built);
    guard.unlock();
    let mut guard = MTRRS.lock();
    *guard.get_mut() = Some(mtrrs);
    guard.unlock();
    Some(root)
}

/// Publishes what the root's vCPUs share once the APs are online, after `vmx::share`: the EPT
/// whose root is `ept`, the capabilities that the CPUs share, the intercept filter of the root's
/// policies, and the platform's `facts`. Without the EPT or the capabilities, it publishes that hv
/// runs no root. Only the first call publishes.
pub fn share(ept: Option<u64>, facts: Facts) {
    if SHARED.claimed.swap(true, Ordering::AcqRel) {
        return;
    }
    let record = match (ept, vmx::shared()) {
        (Some(ept), Some(caps)) => {
            let bitmaps = &raw mut BITMAPS;
            // SAFETY: only the call that claimed the record fills the bitmaps, before it publishes
            // the filter, so no CPU reads them meanwhile, and they never change afterwards.
            let filter = unsafe {
                (*bitmaps).fill(&Intercepted(facts.io));
                Filter::new(&*bitmaps, vmx::physical(bitmaps as u64))
            };
            Some(Record {
                ept,
                caps,
                filter,
                facts,
            })
        }
        _ => {
            info!("no root to run without VMX");
            None
        }
    };
    // SAFETY: only the call that claimed the record writes it, before it publishes it.
    unsafe { *SHARED.record.get() = record };
    SHARED.published.store(true, Ordering::Release);
}

/// What the root's vCPUs share, once the bootstrap processor has published it: `None` if hv runs
/// no root.
#[allow(
    dead_code,
    reason = "the root's run loop, in the next change, reads it"
)]
fn shared() -> Option<Record> {
    while !SHARED.published.load(Ordering::Acquire) {
        hv_intrinsics::cpu::pause();
    }
    // SAFETY: the record never changes once published.
    unsafe { *SHARED.record.get() }
}
