// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's identity EPT and its MTRRs at boot (docs/architecture/memory.md, "The root's EPT").
//! The EPT maps every frame that the root may reach: the frame table's root, shared, and reserved
//! frames, everything but hv's, each at its own address, below the physical-address width that
//! VMX discovery reports, which TME-MK's key IDs narrow below MAXPHYADDR. Each frame's memory
//! type comes from the bootstrap processor's MTRRs through hv-ept's host physical-type map, by
//! what the frame is: RAM and the reserved memory that the memory map lists keep their MTRR type,
//! and MMIO keeps only UC or WC, whether the map lists it as MMIO or leaves it out. The VT-d
//! units' registers are hv's frames, so the root never reaches them. The EPT keeps its large pages
//! even on processors that iTLB multihit affects (CVE-2018-12207), since the root is trusted for
//! availability (docs/architecture/root-partition.md).
//!
//! The root's MTRRs start out as the bootstrap processor's, which the EPT's memory types follow.
//! hv refuses to start on a processor with more variable ranges than the root can have, since
//! the EPT would miss the types that the others give.

use alloc::vec::Vec;

use hv_abi::boot::PAGE_SIZE;
use hv_boot::map::{FirmwareKind, Kind as MapKind};
use hv_boot::regions::Region as MapRegion;
use hv_ept::mtrr::{self, Kind, MtrrValues, Region};
use hv_ept::root::{Caps, GPA_END, RootEpt, Run};
use hv_intrinsics::{cpu, msr};
use hv_mm::table::{FrameTable, Owner};
use hv_paging::mem::DirectMem;
use hv_partition::root::mtrr::{
    CAP_FIX, CAP_VCNT, DEF_TYPE, FIX4K_C0000, FIX16K_80000, FIX16K_A0000, FIX64K_00000,
    MAX_VARIABLE, MTRRCAP, Mtrrs, PHYSBASE0,
};

use crate::log::{error, info};
use crate::{stop, vtd};

/// CPUID.01H:EDX\[12\]: the processor has MTRRs.
const CPUID_MTRR: u32 = 1 << 12;

/// IA32_VMX_EPT_VPID_CAP's bits for 2-MByte and 1-GByte EPT pages.
const EPT_2M: u64 = 1 << 16;
const EPT_1G: u64 = 1 << 17;

/// The bootstrap processor's MTRRs: IA32_MTRRCAP, IA32_MTRR_DEF_TYPE, the fixed ranges, and the
/// variable ranges as IA32_MTRR_PHYSBASEn and IA32_MTRR_PHYSMASKn by MSR order, up to
/// `MAX_VARIABLE` of them, which is as many as the root has.
struct BootMtrrs {
    cap: u64,
    def_type: u64,
    fixed: [u64; 11],
    variable: [u64; 32],
}

/// Builds the root's identity EPT over the frames below the frame `table`'s limit and the width
/// that an EPT entry's address may have, with the memory map's `regions`, and the root's MTRRs.
/// Returns `None` if the processor lacks what hv needs from VMX, which leaves hv no root to run,
/// and stops hv if the boot pool can't hold the EPT's tables.
pub fn build(table: &FrameTable, regions: &[MapRegion]) -> Option<(RootEpt<DirectMem>, Mtrrs)> {
    let raw = hv_vmx::cpu::read_raw();
    let vmx = match hv_vmx::caps::discover(&raw) {
        Ok(vmx) => vmx,
        Err(missing) => {
            info!("root EPT: none, VMX lacks {missing:?}");
            return None;
        }
    };
    // The MTRRs' masks span MAXPHYADDR, but an EPT entry may hold only the address bits that
    // TME-MK's key IDs leave (`phys_width`, as VMX discovery reports it): the others are reserved.
    let maxphyaddr = u64::from(raw.cpuid_80000008_eax & 0xff);
    let width = vmx.offer().phys_width;
    let caps = Caps {
        page_2m: raw.ept_vpid_cap & EPT_2M != 0,
        page_1g: raw.ept_vpid_cap & EPT_1G != 0,
        maxphyaddr: width,
    };
    let boot = read_mtrrs();
    let Some(mtrrs) = Mtrrs::new(
        boot.cap,
        boot.def_type,
        boot.fixed,
        boot.variable,
        maxphyaddr,
    ) else {
        stop::fatal(|| error!("hv refuses to start: MAXPHYADDR is {maxphyaddr} bits"));
    };
    let pairs: Vec<(u64, u64)> = boot.variable.chunks(2).map(|p| (p[0], p[1])).collect();
    let count = (boot.cap & CAP_VCNT) as usize;
    let values = MtrrValues {
        def_type: boot.def_type,
        fixed: boot.fixed,
        variable: &pairs[..count],
        maxphyaddr,
    };
    let end = (1u64 << width.min(48)).min(GPA_END) / PAGE_SIZE;
    let runs = runs(table, regions, &values, table.frames().min(end));
    // SAFETY: the tables' frames come from the boot pool, which hv uses for nothing else and
    // which its page tables keep at their identity addresses for good.
    let mem = unsafe { DirectMem::new(0) };
    match RootEpt::new(&runs, caps, mem, &mut vtd::PoolFrames) {
        Ok(ept) => {
            info!(
                "root EPT: {} runs, root table at {:#x}",
                runs.len(),
                ept.root()
            );
            Some((ept, mtrrs))
        }
        Err(e) => stop::fatal(|| error!("hv refuses to start: the root's EPT: {e:?}")),
    }
}

/// Reads this processor's MTRRs: none if CPUID doesn't enumerate them, which leaves them disabled
/// and every memory type UC. Stops hv if the processor has more than `MAX_VARIABLE` variable
/// ranges.
fn read_mtrrs() -> BootMtrrs {
    let mut boot = BootMtrrs {
        cap: 0,
        def_type: 0,
        fixed: [0; 11],
        variable: [0; 32],
    };
    if cpu::cpuid(1, 0).edx & CPUID_MTRR == 0 {
        return boot;
    }
    // SAFETY: CPUID enumerates the MTRRs, and reading one has no side effect.
    boot.cap = unsafe { msr::read(MTRRCAP) };
    let count = boot.cap & CAP_VCNT;
    if count > MAX_VARIABLE {
        stop::fatal(|| {
            error!(
                "hv refuses to start: {count} variable MTRRs, more than the root's {MAX_VARIABLE}"
            )
        });
    }
    let fixed = [FIX64K_00000, FIX16K_80000, FIX16K_A0000]
        .into_iter()
        .chain((0..8).map(|i| FIX4K_C0000 + i));
    // SAFETY: IA32_MTRRCAP enumerates the fixed and variable ranges read below, and reading MTRRs
    // has no side effect.
    unsafe {
        boot.def_type = msr::read(DEF_TYPE);
        if boot.cap & CAP_FIX != 0 {
            for (slot, index) in boot.fixed.iter_mut().zip(fixed) {
                *slot = msr::read(index);
            }
        }
        for i in 0..2 * count as u32 {
            boot.variable[i as usize] = msr::read(PHYSBASE0 + i);
        }
    }
    boot
}

/// The runs of frames below `end` that the root reaches, by address, each with the memory type
/// that `mtrrs` gives its frames, as hv-ept's physical-type map applies it to what the frame
/// table and the memory map's `regions` say the frames are. Runs of one type that touch become
/// one, so the EPT can map them with pages as large as their alignment allows.
fn runs(table: &FrameTable, regions: &[MapRegion], mtrrs: &MtrrValues, end: u64) -> Vec<Run> {
    let mut runs: Vec<Run> = Vec::new();
    let mut frame = 0;
    while frame < end {
        let (owner, next) = table.run(frame);
        let next = next.min(end);
        let reached = matches!(owner, Owner::Root | Owner::Shared { .. } | Owner::Reserved);
        while reached && frame < next {
            let (kind, until) = match owner {
                Owner::Reserved => reserved(regions, frame),
                _ => (Kind::Ram, next),
            };
            let until = until.min(next);
            let region = Region {
                start: frame * PAGE_SIZE,
                pages: until - frame,
                kind,
            };
            let mut start = region.start;
            while start < until * PAGE_SIZE {
                let run = mtrr::run_at(mtrrs, &region, start);
                start = run.start + run.pages * PAGE_SIZE;
                match runs.last_mut() {
                    Some(last)
                        if last.memtype == run.memtype
                            && last.start + last.pages * PAGE_SIZE == run.start =>
                    {
                        last.pages += run.pages;
                    }
                    _ => runs.push(run),
                }
            }
            frame = until;
        }
        frame = next;
    }
    runs
}

/// What the reserved frame `frame` is, and where that ends: up to the end of the memory map's
/// region that holds it, MMIO if the map lists the region as MMIO and firmware memory otherwise;
/// or MMIO up to the next region, since the map lists no MMIO but the firmware's own.
fn reserved(regions: &[MapRegion], frame: u64) -> (Kind, u64) {
    let i = regions.partition_point(|r| r.start + r.pages <= frame);
    match regions.get(i) {
        Some(r) if r.start <= frame => {
            let kind = match r.kind {
                MapKind::Firmware(FirmwareKind::Mmio) => Kind::Mmio,
                _ => Kind::Reserved,
            };
            (kind, r.start + r.pages)
        }
        Some(r) => (Kind::Mmio, r.start),
        None => (Kind::Mmio, u64::MAX),
    }
}
