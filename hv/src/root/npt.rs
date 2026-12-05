// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's identity NPT (docs/architecture/svm-events-and-paging.md, "The root's memory
//! types"), the SVM twin of its EPT (`ept`). It maps the same frames, each at its own address,
//! below the physical-address width that SVM discovery reports (MAXPHYADDR less what memory
//! encryption takes), and gives each the type that the root's MTRRs, the bootstrap processor's at
//! first, give it, as the EPT does: a leaf selects the entry of hv's PAT that holds the type
//! (`hv_paging::hv::PAT`). Unlike an EPT's types, an NPT's combine with the physical MTRRs, which
//! hv leaves as firmware set them, so a root MTRR write can't make memory that firmware made
//! uncacheable cacheable, nor make memory write-back unless firmware's type is. Until the root
//! writes its MTRRs, its accesses get bare metal's types, with its paging on and CR0.CD clear,
//! but for a WC mapping of the root's over WP, WT, or WB memory, which gets WC+, write combining
//! that also probes the caches.
//!
//! The SVM wiring builds it and hands its root table to the root's VMCBs as their nested CR3, and
//! it goes to the partition table once the table's ports take NPT.

use alloc::vec::Vec;

use hv_boot::regions::Region as MapRegion;
use hv_ept::mtrr::Region;
use hv_ept::root::{Caps, Root};
use hv_intrinsics::cpu;
use hv_mm::table::FrameTable;
use hv_paging::mem::DirectMem;
use hv_paging::npt::Npt;
use hv_partition::root::mtrr::Mtrrs;

use super::ept::{Identity, identity};
use crate::log::{error, info};
use crate::{stop, vtd};

/// The root's identity NPT, hv-ept's verified `Root` over NPT, with the root's MTRR values, which
/// its types follow, the spans of frames that the root reaches, by what they are, which those
/// values type, and MAXPHYADDR, which the values' masks span. Its tables come from the boot pool,
/// which hv never frees.
pub struct RootNpt {
    npt: Root<Npt, DirectMem>,
    mtrrs: Mtrrs,
    spans: Vec<Region>,
    maxphyaddr: u64,
}

impl RootNpt {
    /// The address of the root table, which the root's VMCBs take as their nested CR3.
    pub fn root(&self) -> u64 {
        self.npt.root()
    }
}

/// Builds the root's identity NPT over the frames below the frame `table`'s limit, with the
/// memory map's `regions`, on processors with `caps`: 2 MiB pages, 1 GiB pages where CPUID
/// enumerates them, and the physical-address width that SVM discovery reports, which bounds the
/// frames. The root's MTRRs start out as this processor's. Stops hv where `ept`'s `identity`
/// does, or if the boot pool can't hold the NPT's tables.
pub fn build(table: &FrameTable, regions: &[MapRegion], caps: Caps) -> RootNpt {
    let maxphyaddr = u64::from(cpu::cpuid(0x8000_0008, 0).eax & 0xff);
    let Identity {
        mtrrs,
        spans,
        runs,
        maxphyaddr,
    } = identity(table, regions, maxphyaddr, caps.maxphyaddr, "NPT");
    // SAFETY: the tables' frames come from the boot pool, which hv uses for nothing else and
    // which its page tables keep at their identity addresses for good.
    let mem = unsafe { DirectMem::new(0) };
    match Root::<Npt, DirectMem>::new(&runs, caps, mem, &mut vtd::PoolFrames) {
        Ok(npt) => {
            info!(
                "root NPT: {} runs, root table at {:#x}",
                runs.len(),
                npt.root()
            );
            RootNpt {
                npt,
                mtrrs,
                spans,
                maxphyaddr,
            }
        }
        Err(e) => stop::fatal(|| error!("hv refuses to start: the root's NPT: {e:?}")),
    }
}
