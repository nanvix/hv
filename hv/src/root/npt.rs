// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's identity NPT (docs/architecture/svm-events-and-paging.md, "The root's memory
//! types"), the SVM twin of its EPT (`ept`). It maps the same frames, each at its own address,
//! below the physical-address width that SVM discovery reports (MAXPHYADDR, with memory encryption
//! off), and gives each the type that the root's MTRRs, the bootstrap processor's at first, give
//! it, as the EPT does: a leaf selects the entry of hv's PAT that holds the type
//! (`hv_paging::hv::PAT`). Unlike an EPT's types, an NPT's combine with the physical MTRRs, which
//! hv leaves as firmware set them, so a root MTRR write can't make memory that firmware made
//! uncacheable cacheable, nor make memory write-back unless firmware's type is. Until the root
//! writes its MTRRs, its leaves keep the types that they take at boot, and its accesses get bare
//! metal's types, with its paging on and CR0.CD clear, but for a WC mapping of the root's over WP,
//! WT, or WB memory, which gets WC+, write combining that also probes the caches (hv-paging's
//! `npt::proofs::lemma_mtrr_typed`, hv-hwspec's `svm::memtype::proofs::lemma_bare_metal`).
//!
//! AMD's firmware can also make the memory between 4 GiB and TOP_MEM2 write-back by default,
//! through SYSCFG (APM Vol. 2 §3.2.1, §7.9.4). hv-ept's MTRR map gives those frames that type
//! (hv-hwspec's `svm::mtrr`), from SYSCFG and TOP_MEM2 as the bootstrap processor reads them, at
//! boot and for the root's MTRR writes alike. hv refuses to start where SYSCFG asks for the
//! override without enabling TOP_MEM2, which leaves the type of that memory undefined, or where it
//! can't read TOP_MEM2. Before it reads the MTRRs, hv clears SYSCFG's MtrrFixDramModEn, as Linux
//! does, so that each fixed-range byte reads as its type alone.
//!
//! The SVM wiring builds it and hands its root table to the root's VMCBs as their nested CR3, and
//! the partition table holds it through the root port's adapter, `RootSpace<Npt>`, as it holds the
//! EPT under VMX (`ept::RootSpace`).

use hv_boot::regions::Region as MapRegion;
use hv_ept::root::{Caps, GPA_END};
use hv_intrinsics::{cpu, msr};
use hv_mm::table::FrameTable;
use hv_paging::npt::Npt;
use hv_partition::root::mtrr::{DEF_TYPE, Mtrrs};

use super::ept::{Hiding, RootSpace, Tom2, identity};
use crate::log::{error, warning};
use crate::stop;

/// SYSCFG, whose MtrrFixDramModEn (bit 19) makes the fixed-range MTRRs' RdMem and WrMem attributes
/// readable and writable, whose MtrrTom2En (bit 21) enables TOP_MEM2, and whose Tom2ForceMemTypeWB
/// (bit 22) makes the memory between 4 GiB and TOP_MEM2 write-back by default; and TOP_MEM2, which
/// holds the end of that memory.
const SYSCFG: u32 = 0xc001_0010;
const MTRR_FIX_DRAM_MOD_EN: u64 = 1 << 19;
const MTRR_TOM2_EN: u64 = 1 << 21;
const TOM2_FORCE_WB: u64 = 1 << 22;
const TOP_MEM2: u32 = 0xc001_001d;

/// IA32_MTRR_DEF_TYPE's E (bit 11).
const DEF_TYPE_E: u64 = 1 << 11;

/// The address width of the root's NPT, which bounds the frames that the root may reach, as the
/// EPT's does under VMX (`ept::ept_width`): the physical-address width that SVM discovery reports
/// (MAXPHYADDR), and at most 48 bits, which a 4-level NPT translates (`GPA_END`). `None` where the
/// processor lacks what hv needs from SVM.
pub fn npt_width() -> Option<u32> {
    // SAFETY: the bootstrap processor, which builds the frame table, loaded hv's IDT before anything
    // else.
    let raw = unsafe { hv_svm::cpu::read_raw() };
    let width = hv_svm::caps::discover(&raw).ok()?.svm().phys_width;
    Some(width.min(u64::from(GPA_END.trailing_zeros())) as u32)
}

/// Builds the root's identity NPT over the frames below the frame `table`'s limit, with the
/// memory map's `regions`, on processors with `caps`: 2 MiB pages, 1 GiB pages where CPUID
/// enumerates them, and the physical-address width that SVM discovery reports, which bounds the
/// frames. It has the aliases of the functions that hv hides (`hiding`), whose frame of all ones
/// the identity leaves out. The root's MTRRs start out as this processor's, which the NPT keeps
/// with MAXPHYADDR, which their masks span, and SYSCFG and TOP_MEM2 (`amd_mtrrs`), which type them
/// with the MTRRs. Stops hv where `ept`'s `identity` does, where the processor refuses to clear
/// MtrrFixDramModEn, where firmware asks for the TOP_MEM2 override in a way that the map can't type
/// (`tom2_undefined`), or if the boot pool can't hold the NPT's tables.
pub fn build(
    table: &FrameTable,
    regions: &[MapRegion],
    caps: Caps,
    hiding: Hiding,
) -> RootSpace<Npt> {
    let maxphyaddr = u64::from(cpu::cpuid(0x8000_0008, 0).eax & 0xff);
    let (tom2, top) = amd_mtrrs();
    let identity = identity(
        table,
        regions,
        maxphyaddr,
        caps.maxphyaddr,
        "NPT",
        hiding.ones,
        tom2,
    );
    if tom2_undefined(&identity.mtrrs, tom2.syscfg, top) {
        stop::fatal(|| {
            error!(
                "hv refuses to start: SYSCFG ({:#x}) asks for a write-back default above 4 GiB \
                 without a TOP_MEM2 that bounds it, which leaves the type of that memory undefined",
                tom2.syscfg
            )
        });
    }
    RootSpace::new(identity, &hiding.aliases(), caps, maxphyaddr, "NPT")
}

/// SYSCFG and TOP_MEM2 on this processor, the bootstrap processor, for hv-ept's map, once it
/// clears SYSCFG's MtrrFixDramModEn, the only bit of SYSCFG that hv writes, keeping every other bit
/// as it read it. With the bit set, the fixed-range MTRRs read with their RdMem and WrMem
/// attributes, which no memory type decodes (hv-hwspec's `svm::mtrr`); with it clear, they read as
/// 0 and still take effect (APM Vol. 2 §3.2.1), so each byte holds its type alone. Linux clears it
/// at boot too. hv does it before it reads the MTRRs, the only ones that hv reads, whose shadow the
/// root reads, and the root's own SYSCFG writes are dropped, so the root never sets it again. Where
/// the processor has no SYSCFG, the first value is `Tom2::NONE`, which leaves the MTRRs alone to
/// type the frames. The second is TOP_MEM2 as hv reads it, or `None` where hv can't. Stops hv if the
/// processor refuses the write.
fn amd_mtrrs() -> (Tom2, Option<u64>) {
    // SAFETY: reading SYSCFG and TOP_MEM2 changes nothing, and hv's #GP handler resumes after a
    // read that the processor refuses, as one without them does.
    let (syscfg, top) = unsafe { (msr::try_read(SYSCFG), msr::try_read(TOP_MEM2)) };
    let Some(mut syscfg) = syscfg else {
        return (Tom2::NONE, top);
    };
    if syscfg & MTRR_FIX_DRAM_MOD_EN != 0 {
        warning!("SYSCFG ({syscfg:#x}): firmware left MtrrFixDramModEn set, which hv clears");
        syscfg &= !MTRR_FIX_DRAM_MOD_EN;
        // SAFETY: clearing MtrrFixDramModEn only stops reads and writes of the fixed-range MTRRs
        // from reaching their RdMem and WrMem attributes, which keep taking effect, and the rest of
        // SYSCFG goes back as hv read it. hv's #GP handler resumes after a write that the
        // processor refuses.
        if !unsafe { msr::try_write(SYSCFG, syscfg) } {
            stop::fatal(|| {
                error!(
                    "hv refuses to start: the processor refuses to clear SYSCFG's MtrrFixDramModEn"
                )
            });
        }
    }
    let tom2 = Tom2 {
        syscfg,
        top_mem2: top.unwrap_or(0),
    };
    (tom2, top)
}

/// Whether firmware asks, with the MTRRs `mtrrs` enabled, for the memory between 4 GiB and TOP_MEM2
/// to be write-back by default (SYSCFG `syscfg`'s Tom2ForceMemTypeWB) where hv-ept's map can't
/// type it: with TOP_MEM2 disabled (MtrrTom2En clear), which leaves its type undefined
/// (hv-hwspec's `svm::mtrr`), or with TOP_MEM2 `top` unreadable, so that hv can't bound it.
fn tom2_undefined(mtrrs: &Mtrrs, syscfg: u64, top: Option<u64>) -> bool {
    let enabled = mtrrs.read(DEF_TYPE).unwrap_or(0) & DEF_TYPE_E != 0;
    syscfg & TOM2_FORCE_WB != 0 && enabled && (syscfg & MTRR_TOM2_EN == 0 || top.is_none())
}
