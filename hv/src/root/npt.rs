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
//! AMD's firmware can also make the memory between 4 GiB and TOP_MEM2 write-back by default,
//! through SYSCFG (APM Vol. 2 §7.9.1), which hv-ept's MTRR map doesn't model. Where that changes
//! a type, the map would give those frames the MTRRs' default type, which the physical override
//! can't make cacheable again, so hv refuses to start there until the map models it.
//!
//! The SVM wiring builds it and hands its root table to the root's VMCBs as their nested CR3, and
//! it goes to the partition table once the table's ports take NPT.

use alloc::vec::Vec;

use hv_boot::regions::Region as MapRegion;
use hv_ept::mtrr::Region;
use hv_ept::root::{Caps, Root};
use hv_intrinsics::{cpu, msr};
use hv_mm::table::FrameTable;
use hv_paging::mem::DirectMem;
use hv_paging::npt::Npt;
use hv_partition::root::mtrr::{DEF_TYPE, Mtrrs};

use super::ept::{Identity, identity};
use crate::log::{error, info};
use crate::{stop, vtd};

/// SYSCFG, whose MtrrTom2En (bit 21) enables TOP_MEM2, and whose Tom2ForceMemTypeWB (bit 22)
/// makes the memory between 4 GiB and TOP_MEM2 write-back by default; and TOP_MEM2.
const SYSCFG: u32 = 0xc001_0010;
const MTRR_TOM2_EN: u64 = 1 << 21;
const TOM2_FORCE_WB: u64 = 1 << 22;
const TOP_MEM2: u32 = 0xc001_001d;

/// IA32_MTRR_DEF_TYPE's E (bit 11), and the type field's WB.
const DEF_TYPE_E: u64 = 1 << 11;
const WB: u64 = 6;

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
/// does, where firmware's TOP_MEM2 override would change a type (`tom2_override`), or if the boot
/// pool can't hold the NPT's tables.
pub fn build(table: &FrameTable, regions: &[MapRegion], caps: Caps) -> RootNpt {
    let maxphyaddr = u64::from(cpu::cpuid(0x8000_0008, 0).eax & 0xff);
    let Identity { mtrrs, spans, runs } =
        identity(table, regions, maxphyaddr, caps.maxphyaddr, "NPT");
    if let Some(top) = tom2_override(&mtrrs) {
        stop::fatal(|| {
            error!(
                "hv refuses to start: SYSCFG makes the memory between 4 GiB and TOP_MEM2 ({top:#x}) \
                 write-back over the MTRRs' default type, which the root's NPT doesn't model yet"
            )
        });
    }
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

/// TOP_MEM2, if firmware makes the memory between 4 GiB and it write-back by default, through
/// SYSCFG's MtrrTom2En and Tom2ForceMemTypeWB, while the MTRRs `mtrrs` give a default other than
/// WB. Then frames there that no variable MTRR covers would differ in type from bare metal's.
fn tom2_override(mtrrs: &Mtrrs) -> Option<u64> {
    // SAFETY: reading SYSCFG and TOP_MEM2 changes nothing, and hv's #GP handler resumes after a
    // read that the processor refuses, as one without them does.
    let (syscfg, top) = unsafe { (msr::try_read(SYSCFG)?, msr::try_read(TOP_MEM2)?) };
    let def_type = mtrrs.read(DEF_TYPE).unwrap_or(0);
    let forced = syscfg & (MTRR_TOM2_EN | TOM2_FORCE_WB) == MTRR_TOM2_EN | TOM2_FORCE_WB;
    let default_wb = def_type & DEF_TYPE_E != 0 && def_type & 0xff == WB;
    (forced && top > 1 << 32 && !default_wb).then_some(top)
}
