// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root partition (docs/architecture/root-partition.md; PLAN §4.3, §9.4 `root-vmx`). At boot,
//! the bootstrap processor builds the root's identity EPT and its MTRRs (`ept`), which hv keeps for
//! the root's vCPUs.

mod ept;

use hv_boot::regions::Region as MapRegion;
use hv_ept::root::RootEpt;
use hv_mm::table::FrameTable;
use hv_paging::mem::DirectMem;
use hv_partition::root::mtrr::Mtrrs;
use hv_smp::lock::{TicketLock, Unconstrained};

/// The root's identity EPT and its MTRRs, from boot on (`build`). Deposits and the root's MTRR
/// writes change the EPT once the partition manager holds it.
static EPT: TicketLock<Option<RootEpt<DirectMem>>, Unconstrained> = TicketLock::new(None);
static MTRRS: TicketLock<Option<Mtrrs>, Unconstrained> = TicketLock::new(None);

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
