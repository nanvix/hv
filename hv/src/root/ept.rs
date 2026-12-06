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
//!
//! The partition table holds the root's identity tables, whatever their format, through one port
//! adapter (`RootSpace`): this EPT under VMX, and the root's NPT under SVM (`npt`), which maps the
//! same frames with the same types (`identity`). Once built, the tables' root table and the spans of
//! the frames that the root reaches are published for readers that take no lock (`tables_root`,
//! `frame_kind`, and `tables_load`): the root's fetch port walks the tables from an exit while
//! other CPUs change them.

use alloc::boxed::Box;
use alloc::vec::Vec;
use core::ptr;
use core::sync::atomic::{AtomicPtr, AtomicU64, Ordering};

use hv_abi::boot::PAGE_SIZE;
use hv_boot::map::{FirmwareKind, Kind as MapKind};
use hv_boot::regions::Region as MapRegion;
use hv_ept::mtrr::{self, Kind, MtrrValues, Region};
use hv_ept::root::{Alias, Caps, GPA_END, Root, Run};
use hv_intrinsics::{cpu, msr};
use hv_mm::table::{FrameTable, Owner};
use hv_paging::ept::Ept;
use hv_paging::mem::{DirectLoad, DirectMem};
use hv_paging::nested::Nested;
use hv_partition::ports::{self, NoMemory};
use hv_partition::root::mtrr::{
    CAP_FIX, CAP_VCNT, DEF_TYPE, FIX4K_C0000, FIX16K_80000, FIX16K_A0000, FIX64K_00000,
    MAX_VARIABLE, MTRRCAP, Mtrrs, PHYSBASE0, variable_count,
};

use crate::log::{error, info};
use crate::{memory, stop, vtd};

/// CPUID.01H:EDX\[12\]: the processor has MTRRs.
const CPUID_MTRR: u32 = 1 << 12;

/// IA32_VMX_EPT_VPID_CAP's bits for 2-MByte and 1-GByte EPT pages.
const EPT_2M: u64 = 1 << 16;
const EPT_1G: u64 = 1 << 17;

/// The fixed-range MTRRs in address order: IA32_MTRR_FIX64K_00000, IA32_MTRR_FIX16K_80000 and
/// _A0000, and IA32_MTRR_FIX4K_C0000 to _F8000.
const FIXED: [u32; 11] = [
    FIX64K_00000,
    FIX16K_80000,
    FIX16K_A0000,
    FIX4K_C0000,
    FIX4K_C0000 + 1,
    FIX4K_C0000 + 2,
    FIX4K_C0000 + 3,
    FIX4K_C0000 + 4,
    FIX4K_C0000 + 5,
    FIX4K_C0000 + 6,
    FIX4K_C0000 + 7,
];

/// The bootstrap processor's MTRRs: IA32_MTRRCAP, IA32_MTRR_DEF_TYPE, the fixed ranges, and the
/// variable ranges as IA32_MTRR_PHYSBASEn and IA32_MTRR_PHYSMASKn by MSR order, up to
/// `MAX_VARIABLE` of them, which is as many as the root has.
struct BootMtrrs {
    cap: u64,
    def_type: u64,
    fixed: [u64; 11],
    variable: [u64; 32],
}

/// The root's identity tables in format `F` as the partition table holds them
/// (`hv_partition::ports::RootEpt`), the EPT (`build`) or the NPT (`npt::build`): hv-ept's
/// verified identity `Root`, the root's MTRR values, which the memory types of its translations
/// follow, the spans of frames that the root reaches, by what they are, which those values type,
/// MAXPHYADDR, which the values' masks span, and SYSCFG and TOP_MEM2 (`Tom2`), which type them
/// with the values on AMD's processors. Hiding a frame, and splitting pages for new
/// memory types, take tables from the boot pool, which hv never frees: a revealed frame goes back
/// into the slot that its hide left. Tables that take no deposits (`without_deposits`) hide no
/// frame.
pub struct RootSpace<F: Nested> {
    tables: Root<F, DirectMem>,
    mtrrs: Mtrrs,
    spans: Vec<Region>,
    maxphyaddr: u64,
    tom2: Tom2,
    deposits: bool,
}

impl<F: Nested> RootSpace<F> {
    /// Builds the root's identity `name`d tables ("EPT" or "NPT") over the runs that `identity`
    /// gives, with `aliases` (`aliases`), with `caps`, on a processor with MAXPHYADDR `maxphyaddr`,
    /// with tables from the boot pool, and keeps the MTRRs and spans with them. Stops hv if the
    /// boot pool can't hold them, or if hv-ept refuses the aliases.
    pub(super) fn new(
        identity: Identity,
        aliases: &[Alias],
        caps: Caps,
        maxphyaddr: u64,
        name: &str,
    ) -> Self {
        let Identity {
            mtrrs,
            spans,
            runs,
            tom2,
        } = identity;
        // SAFETY: the tables' frames come from the boot pool, which hv uses for nothing else and
        // which its page tables keep at their identity addresses for good.
        let mem = unsafe { DirectMem::new(0) };
        match Root::<F, DirectMem>::new(&runs, aliases, caps, mem, &mut vtd::PoolFrames) {
            Ok(tables) => {
                info!(
                    "root {name}: {} runs and {} aliases, root table at {:#x}",
                    runs.len(),
                    aliases.len(),
                    tables.root()
                );
                publish(tables.root(), &spans);
                RootSpace {
                    tables,
                    mtrrs,
                    spans,
                    maxphyaddr,
                    tom2,
                    deposits: true,
                }
            }
            Err(e) => stop::fatal(|| error!("hv refuses to start: the root's {name}: {e:?}")),
        }
    }

    /// The same tables, which take no deposits from now on: `hide` refuses every frame through the
    /// port's `NoMemory`, before it touches them, so DepositMemory fails with InsufficientMemory,
    /// as when the boot pool has no table for a split, and they stay as they are. `reveal` and the
    /// MTRRs' splits and retypes still work. The root's NPT takes this until T4 step 4's shootdown
    /// flush through each CPU's ASIDs, the NMI's purge included, is in, with the SVM clauses of
    /// "hv's caches through a hold" approved (svm-backend.md, step 3): that PR lifts it. T4's NPT
    /// instance alone doesn't make a deposit safe.
    pub(super) fn without_deposits(self) -> Self {
        RootSpace {
            deposits: false,
            ..self
        }
    }
}

/// The root table of the root's identity tables, or 0 before they're built, and the spans of the
/// frames that the root reaches, which `RootSpace::new` publishes once it has built the tables.
/// Neither changes once published.
static TABLE: AtomicU64 = AtomicU64::new(0);
static SPANS: AtomicPtr<&'static [Region]> = AtomicPtr::new(ptr::null_mut());

/// Publishes a copy of `spans` and then the root table at `table`, once, so that a reader that
/// finds the root table finds the spans too: a later build, from the same memory map, publishes
/// nothing.
fn publish(table: u64, spans: &[Region]) {
    if !SPANS.load(Ordering::Acquire).is_null() {
        return;
    }
    let spans: &'static [Region] = Vec::leak(spans.to_vec());
    let spans = Box::leak(Box::new(spans));
    if SPANS
        .compare_exchange(ptr::null_mut(), spans, Ordering::AcqRel, Ordering::Acquire)
        .is_ok()
    {
        TABLE.store(table, Ordering::Release);
    }
}

/// Loads of the entries of the root's identity tables, for a walk that takes no lock, as the root's
/// fetch port's walk of its NPT is.
///
/// # Safety
///
/// Every walk through the loader must start at the root table that [`tables_root`] gives. It then
/// reaches only the root's tables, which come from the boot pool, stay at their identity addresses
/// for good, and which hv never unlinks or frees (`RootSpace`). Each change to an entry is one
/// store, and a split links a table only once it's filled. So the walk needs nothing held back for
/// the tables' sake. Whoever reads a frame that the walk finds must still keep it the root's until
/// the read ends: by walking and reading in one `shootdown::withheld`, so that no deposit hands
/// the frame out meanwhile.
pub unsafe fn tables_load() -> DirectLoad {
    // SAFETY: the caller's walks reach only the root's tables (this function's contract), which
    // are RAM at their identity addresses for good (`RootSpace::new`).
    unsafe { DirectMem::new(0).loads() }
}

/// The address of the root table of the root's identity tables, which the root's VMCBs hold as
/// their nested CR3, and its VMCSs in their EPT pointer, once `RootSpace::new` has built them.
pub fn tables_root() -> Option<u64> {
    let table = TABLE.load(Ordering::Acquire);
    (table != 0).then_some(table)
}

/// What the frame numbered `frame` (an address over the page size) is by the frame table and the
/// memory map at boot, if the root reaches it: RAM, reserved memory, or MMIO (`spans`). None for
/// the frames that the root never reaches, hv's among them, and before `RootSpace::new` has
/// published the spans. A deposit doesn't change it: it hides the frame from the root's tables,
/// not from the spans.
pub fn frame_kind(frame: u64) -> Option<Kind> {
    let spans = SPANS.load(Ordering::Acquire);
    if spans.is_null() {
        return None;
    }
    // SAFETY: `publish` stores, with Release ordering, which this load's Acquire pairs with, a
    // pointer to a leaked slice that nothing changes or frees.
    let spans: &[Region] = unsafe { *spans };
    let pa = frame.checked_mul(PAGE_SIZE)?;
    let i = spans.partition_point(|s| s.start + s.pages * PAGE_SIZE <= pa);
    spans.get(i).filter(|s| s.start <= pa).map(|s| s.kind)
}

impl<F: Nested> ports::RootEpt for RootSpace<F> {
    type Mtrrs = Mtrrs;
    type F = F;

    fn hide(&mut self, frame: u64) -> Result<(), NoMemory> {
        if !self.deposits {
            return Err(NoMemory);
        }
        self.tables
            .hide(&mut vtd::PoolFrames, frame * PAGE_SIZE)
            .map_err(|_| NoMemory)
    }

    fn reveal(&mut self, frame: u64) {
        let pa = frame * PAGE_SIZE;
        let i = self
            .spans
            .partition_point(|s| s.start + s.pages * PAGE_SIZE <= pa);
        let kind = self.spans[i].kind;
        let memtype = with_values(&self.mtrrs, self.maxphyaddr, self.tom2, |values| {
            mtrr::memtype(kind, mtrr::mtrr_type_at(values, pa))
        });
        self.tables.reveal(pa, memtype);
    }

    fn current_mtrrs(&self) -> &Mtrrs {
        &self.mtrrs
    }

    fn root(&self) -> u64 {
        self.tables.root()
    }

    fn translate(&self, gfn: u64) -> Option<(u64, ports::Rights)> {
        self.tables.lookup(gfn).map(|(frame, r)| {
            let rights = ports::Rights {
                read: r.read,
                write: r.write,
                execute: r.execute,
            };
            (frame, rights)
        })
    }

    /// The boot pool's frames, where every one of the tables comes from (`vtd::PoolFrames`).
    fn reserve_span(&self) -> (u64, u64) {
        memory::pool_span()
    }

    /// Splits the pages that cross an end of a run of the memory types that `new` gives. If the
    /// boot pool runs out, the pages that it split stay split, with their types. It takes no
    /// memory but the tables': the runs come one by one (`Typed`).
    fn split_mtrrs(&mut self, new: &Mtrrs) -> Result<bool, NoMemory> {
        let tables = &mut self.tables;
        with_values(new, self.maxphyaddr, self.tom2, |values| {
            let mut split = false;
            for run in Typed::new(&self.spans, values) {
                for b in [run.start, run.start + run.pages * PAGE_SIZE] {
                    if b < GPA_END {
                        split |= tables
                            .split_at(&mut vtd::PoolFrames, b)
                            .map_err(|_| NoMemory)?;
                    }
                }
            }
            Ok(split)
        })
    }

    /// Retypes the runs that `new` gives, and tells whether they differ from the current values'.
    /// It takes no memory: the runs come one by one (`Typed`).
    fn retype_mtrrs(&mut self, new: &Mtrrs) -> bool {
        let (spans, maxphyaddr, tom2) = (&self.spans, self.maxphyaddr, self.tom2);
        let changed = with_values(&self.mtrrs, maxphyaddr, tom2, |old| {
            with_values(new, maxphyaddr, tom2, |new| {
                !Typed::new(spans, old).eq(Typed::new(spans, new))
            })
        });
        let tables = &mut self.tables;
        with_values(new, maxphyaddr, tom2, |values| {
            for run in Typed::new(spans, values) {
                tables.retype_within(run);
            }
        });
        self.mtrrs = *new;
        changed
    }
}

/// The address width of the root's EPT, which bounds the frames that the root may reach: the
/// physical-address width that VMX discovery reports (MAXPHYADDR less TME-MK's key-ID bits), and
/// at most 48 bits, which a 4-level EPT translates (`GPA_END`). The frame table covers no frame
/// beyond it (`frames::table`), so the EPT maps every frame that the table lets the root reach.
/// `None` where the processor lacks what hv needs from VMX, which leaves hv no root to run.
pub fn ept_width() -> Option<u32> {
    let vmx = hv_vmx::caps::discover(&hv_vmx::cpu::read_raw()).ok()?;
    Some(
        vmx.offer()
            .phys_width
            .min(u64::from(GPA_END.trailing_zeros())) as u32,
    )
}

/// What hv hides from the root of the platform's PCI functions (docs/architecture/boot.md,
/// "AMD-Vi first"): the functions, by DeviceID on segment 0, as the root's port policy hides their
/// configuration spaces (`io::Config::hidden`); segment 0's ECAM frame for bus 0, from the MCFG;
/// and the frame of all ones that the root reads at their ECAM pages (`frames::ones`), which the
/// frame table reserves. hv-partition's `boot_platform` of the three is the root's platform.
#[derive(Clone, Copy)]
pub struct Hiding {
    pub hidden: &'static [u16],
    pub ecam: Option<u64>,
    pub ones: Option<u64>,
}

impl Hiding {
    /// The root's aliases: each hidden function's ECAM page onto the frame of all ones, readable
    /// only, or none without that frame or the ECAM frame. hv-ept's `Root::new` refuses a page or a
    /// target that the root's frames hold, or that its tables can't map.
    pub(super) fn aliases(&self) -> Vec<Alias> {
        let (Some(ones), Some(ecam)) = (self.ones, self.ecam) else {
            return Vec::new();
        };
        let address = |frame: u64| frame.saturating_mul(PAGE_SIZE);
        self.hidden
            .iter()
            .map(|&d| Alias {
                page: address(ecam.saturating_add(u64::from(d))),
                target: address(ones),
            })
            .collect()
    }
}

/// Builds the root's identity EPT over the frames below the frame `table`'s limit and the width
/// that an EPT entry's address may have, with the memory map's `regions`, the root's MTRRs, which
/// start out as this processor's, and the aliases of the functions that hv hides (`hiding`), whose
/// frame of all ones the identity leaves out. Returns the EPT, which keeps the MTRRs, or `None` if
/// the processor lacks what hv needs from VMX, which leaves hv no root to run, and stops hv if the
/// boot pool can't hold the EPT's tables.
pub fn build(table: &FrameTable, regions: &[MapRegion], hiding: Hiding) -> Option<RootSpace<Ept>> {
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
    let identity = identity(
        table,
        regions,
        maxphyaddr,
        width,
        "EPT",
        hiding.ones,
        Tom2::NONE,
    );
    Some(RootSpace::new(
        identity,
        &hiding.aliases(),
        caps,
        maxphyaddr,
        "EPT",
    ))
}

/// What the root's identity tables map, the EPT or the NPT (`npt`): the root's MTRRs, which start
/// out as this processor's, the spans of frames that the root reaches, by what they are, the
/// runs of those frames that the MTRRs type, and SYSCFG and TOP_MEM2, which type them with the
/// MTRRs on AMD's processors.
pub(super) struct Identity {
    pub(super) mtrrs: Mtrrs,
    pub(super) spans: Vec<Region>,
    pub(super) runs: Vec<Run>,
    pub(super) tom2: Tom2,
}

/// What AMD's processors add to the MTRRs' types, for hv-ept's map (`MtrrValues::syscfg` and
/// `top_mem2`, hv-hwspec's `svm::mtrr`): SYSCFG and TOP_MEM2 as the bootstrap processor reads them
/// for the root's NPT (`npt::build`), or 0 for the root's EPT (`NONE`).
#[derive(Clone, Copy)]
pub(super) struct Tom2 {
    pub(super) syscfg: u64,
    pub(super) top_mem2: u64,
}

impl Tom2 {
    /// Intel's processors have no SYSCFG, so the MTRRs alone type the root's EPT.
    pub(super) const NONE: Tom2 = Tom2 {
        syscfg: 0,
        top_mem2: 0,
    };
}

/// What the root's identity `tables` ("EPT" or "NPT"), whose entries hold addresses of `width`
/// bits, map of the frames below the frame `table`'s limit, but the frame of all ones `ones`, with
/// the memory map's `regions`, on a processor with MAXPHYADDR `maxphyaddr`, which the MTRRs' masks
/// span, and SYSCFG and TOP_MEM2 `tom2`. Stops hv where hv-partition refuses the processor's MTRRs,
/// or where the frame table reaches past what the tables can map.
pub(super) fn identity(
    table: &FrameTable,
    regions: &[MapRegion],
    maxphyaddr: u64,
    width: u64,
    tables: &str,
    ones: Option<u64>,
    tom2: Tom2,
) -> Identity {
    let boot = read_mtrrs();
    let mtrrs = match Mtrrs::new(
        boot.cap,
        boot.def_type,
        boot.fixed,
        boot.variable,
        maxphyaddr,
    ) {
        Ok(mtrrs) => mtrrs,
        Err(refusal) => stop::fatal(|| error!("{refusal}")),
    };
    let end = (1u64 << width.min(48)).min(GPA_END) / PAGE_SIZE;
    // The tables must map every frame that the frame table lets the root reach (`hv_partition`'s
    // `root_identity`), which `frames::table` keeps below their width (`ept_width` under VMX).
    if table.frames() > end {
        stop::fatal(|| {
            error!(
                "hv refuses to start: the frame table reaches frame {:#x}, past the root {tables}'s {:#x}",
                table.frames(),
                end
            )
        });
    }
    let spans = spans(table, regions, table.frames(), ones);
    let runs: Vec<Run> = with_values(&mtrrs, maxphyaddr, tom2, |values| {
        Typed::new(&spans, values).collect()
    });
    Identity {
        mtrrs,
        spans,
        runs,
        tom2,
    }
}

/// Reads this processor's MTRRs: none if CPUID doesn't enumerate them, which leaves them disabled
/// and every memory type UC. Stops hv if the processor has more than `MAX_VARIABLE` variable
/// ranges (hv-partition's `variable_count`).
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
    let count = match variable_count(boot.cap) {
        Ok(count) => count,
        Err(refusal) => stop::fatal(|| error!("{refusal}")),
    };
    // SAFETY: IA32_MTRRCAP enumerates the fixed and variable ranges read below, and reading MTRRs
    // has no side effect.
    unsafe {
        boot.def_type = msr::read(DEF_TYPE);
        if boot.cap & CAP_FIX != 0 {
            for (slot, index) in boot.fixed.iter_mut().zip(FIXED) {
                *slot = msr::read(index);
            }
        }
        for i in 0..2 * count as u32 {
            boot.variable[i as usize] = msr::read(PHYSBASE0 + i);
        }
    }
    boot
}

/// The spans of frames below `end` that the root reaches, by address, each with what the frame
/// table and the memory map's `regions` say its frames are. Spans of one kind that touch become
/// one.
fn spans(table: &FrameTable, regions: &[MapRegion], end: u64, ones: Option<u64>) -> Vec<Region> {
    let mut spans: Vec<Region> = Vec::new();
    let mut frame = 0;
    while frame < end {
        // The frame of all ones is reserved, but the root reaches it only at its aliases.
        if ones == Some(frame) {
            frame += 1;
            continue;
        }
        let (owner, next) = table.run(frame);
        let next = match ones {
            Some(ones) if frame < ones => next.min(ones),
            _ => next,
        }
        .min(end);
        let reached = matches!(owner, Owner::Root | Owner::Shared { .. } | Owner::Reserved);
        while reached && frame < next {
            let (kind, until) = match owner {
                Owner::Reserved => reserved(regions, frame),
                _ => (Kind::Ram, next),
            };
            let until = until.min(next);
            let start = frame * PAGE_SIZE;
            match spans.last_mut() {
                Some(last) if last.kind == kind && last.start + last.pages * PAGE_SIZE == start => {
                    last.pages += until - frame;
                }
                _ => spans.push(Region {
                    start,
                    pages: until - frame,
                    kind,
                }),
            }
            frame = until;
        }
        frame = next;
    }
    spans
}

/// The runs of the frames of `spans`, each with the memory type that the MTRR values `values`
/// give its frames, as hv-ept's physical-type map applies it to what the frames are. Runs of one
/// type that touch become one, so the EPT can map them with pages as large as their alignment
/// allows. They come one by one, so that no MTRR write takes heap memory, which hv never frees.
struct Typed<'a> {
    spans: &'a [Region],
    values: &'a MtrrValues<'a>,
    /// The span of the next run, and that run's start.
    span: usize,
    start: u64,
    /// The run after the last one that `next` gave, which its merge stopped at.
    pending: Option<Run>,
}

impl<'a> Typed<'a> {
    fn new(spans: &'a [Region], values: &'a MtrrValues<'a>) -> Self {
        Typed {
            spans,
            values,
            span: 0,
            start: 0,
            pending: None,
        }
    }

    /// The next run of one type within a span, unmerged.
    fn run(&mut self) -> Option<Run> {
        while let Some(span) = self.spans.get(self.span) {
            let start = self.start.max(span.start);
            if start < span.start + span.pages * PAGE_SIZE {
                let run = mtrr::run_at(self.values, span, start);
                self.start = run.start + run.pages * PAGE_SIZE;
                return Some(run);
            }
            self.span += 1;
        }
        None
    }
}

impl Iterator for Typed<'_> {
    type Item = Run;

    fn next(&mut self) -> Option<Run> {
        let mut merged = self.pending.take().or_else(|| self.run())?;
        while let Some(run) = self.run() {
            if run.memtype != merged.memtype || merged.start + merged.pages * PAGE_SIZE != run.start
            {
                self.pending = Some(run);
                break;
            }
            merged.pages += run.pages;
        }
        Some(merged)
    }
}

/// Runs `f` with the values of the MTRRs `mtrrs` as hv-ept's physical-type map reads them, for a
/// processor with MAXPHYADDR `maxphyaddr` and SYSCFG and TOP_MEM2 `tom2`. The variable ranges stay
/// on the stack.
fn with_values<R>(
    mtrrs: &Mtrrs,
    maxphyaddr: u64,
    tom2: Tom2,
    f: impl FnOnce(&MtrrValues) -> R,
) -> R {
    let read = |msr| mtrrs.read(msr).unwrap_or(0);
    let mut fixed = [0; 11];
    for (slot, msr) in fixed.iter_mut().zip(FIXED) {
        *slot = read(msr);
    }
    let count = (read(MTRRCAP) & CAP_VCNT).min(MAX_VARIABLE) as u32;
    let mut variable = [(0, 0); MAX_VARIABLE as usize];
    for (i, slot) in (0..count).zip(variable.iter_mut()) {
        *slot = (read(PHYSBASE0 + 2 * i), read(PHYSBASE0 + 2 * i + 1));
    }
    f(&MtrrValues {
        def_type: read(DEF_TYPE),
        fixed,
        variable: &variable[..count as usize],
        maxphyaddr,
        syscfg: tom2.syscfg,
        top_mem2: tom2.top_mem2,
    })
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
