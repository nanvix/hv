// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The child smoke test, the test hook of the `child-smoke` scenario: hv runs a child's VP through
//! hv-vp's `dispatch`, as DispatchVp does for the root, on every CPU in turn, so that the VP
//! migrates from CPU to CPU. The child is a real-mode guest whose nested tables map only its code
//! page, with a child's control block (its forced intercepts: external interrupts, NMIs, #AC, #DB,
//! RDPMC, and CR8, and hv's ownership of its bits of CR0 and CR4, `hv_vp::exits::OWNED_CR0` and
//! `OWNED_CR4`) and the children's filter, which sends every port access to its VMM. Its code
//! writes port E9h, which goes to the VMM (the smoke test, which completes it), halts, which goes
//! to the VMM too, and then loops on CPUID, which hv handles itself, so every later dispatch
//! returns once hv has handled 64 exits in a row, which the smoke counts. The bootstrap processor
//! builds the child and dispatches it three times, each AP dispatches it once as it starts, and
//! the bootstrap processor dispatches it once more after the
//! APs. Then it dispatches the child's second VP, whose #DB deliveries each raise another #DB (a
//! data breakpoint on its interrupt table's entry), a delivery loop that hv's bounds still end, and
//! last the first VP again with an interrupt waiting, which ends the run with an external-interrupt
//! exit before any CPUID, and stays for the root. That last return counts the flushes of the VP's
//! tag that it took: none under VMX, whose VPs take VPIDs of their own, since the VP last ran on
//! the same CPU. At the end, under VMX, another CPU kicks this one while the first VP runs, and
//! hv-vmx, in this test's builds, takes the child for halted in the state that the kick's exit
//! saves: hv must refuse that state and give the exit up, and still take the kick (`give_up`). The
//! test is generic over the backend that runs the child (`SmokeBackend`), and checks its exits by
//! kind, since their reason codes are the backend's.
//!
//! That's its run under VMX. Under SVM (`svm`, the `svm-child-smoke` scenario), a guest runs only
//! with hv's mitigations, which the bootstrap processor shares once the APs are online, too late
//! for an AP's own dispatch, so the bootstrap processor makes every dispatch then, and the VP
//! doesn't migrate.

mod svm;

use core::marker::PhantomData;
use core::mem::MaybeUninit;
use core::sync::atomic::{AtomicBool, AtomicU32, Ordering};

use hv_abi::vp::WakeSet;
use hv_guest::memo::RawReader;
use hv_guest::regs::Features;
use hv_hypercall::page::Page as HypercallPage;
use hv_intrinsics::msr;
use hv_paging::mem::DirectRam;
use hv_partition::ports::vps::CpuidEntry;
use hv_partition::ports::{NestedRoot, Stores};
use hv_smp::x2apic::Icr;
use hv_virt::block::ControlBlock;
use hv_virt::caps::{Caps, Intercepts};
use hv_virt::exit::{Exit, ExitInfo, GivenUp, HANDLED_LIMIT};
use hv_virt::flush::{CheckSlot, Flush, Refreshed};
use hv_virt::guest::{CHILD_MCE, Owned, Reg, Segment};
use hv_virt::held::Held;
use hv_virt::nested::Rights;
use hv_virt::processor::Processor;
use hv_vmx::block::Block;
use hv_vmx::cpu::{Cpu, Region};
use hv_vmx::filter::{Bitmaps, Filter};
use hv_vmx::run::SMOKE_HALT;
use hv_vmx::vmcs::VmcsRegion;
use hv_vp::child::calls::Calls;
use hv_vp::child::fetch::Port;
use hv_vp::child::{ApicBus, Host, Stop, Windows};
use hv_vp::directory::rearm::RearmCpus;
use hv_vp::directory::{Directory, Records};
use hv_vp::dispatch::{Binding, dispatch};
use hv_vp::exits::{MsrRules, OWNED_CR0, OWNED_CR4};
use hv_vp::inputs::{Inputs, MAX_FIELDS};
use hv_vp::record::{CPUID_ENTRIES, CpuidTable, Record, XsaveArea};
use hv_vp::root::complete;
use hv_vp::switch::ChildFilter;
use hv_vp::switch::held::RootHeld;
use hv_vp::tags::child_vp_tag;
use hv_vp::vps::Blocks;
use hv_vp::vps::xsave::{RESET_FEATURES, reset_area};
use vstd::prelude::{Ghost, Tracked};
use vstd::raw_ptr::PointsTo;

use crate::backend::{Backend, Vmx};
use crate::log::{error, info};
use crate::percpu::PerCpu;
use crate::vmx::physical;
use crate::{apic, percpu, smp, stop, tsc};

/// A 4-KByte page of the child's setup.
#[repr(C, align(4096))]
struct Page([u64; 512]);

/// The child's pages, in this order: its nested tables, and its code page.
const PML4: usize = 0;
const PDPT: usize = 1;
const PD: usize = 2;
const PT: usize = 3;
const CODE: usize = 4;

static mut PAGES: [Page; 5] = [const { Page([0; 512]) }; 5];

/// VMX's I/O and MSR bitmaps for the child: every port access exits, and no MSR access does.
static mut BITMAPS: Bitmaps = Bitmaps {
    io: [0; 1024],
    msr: [0; 512],
};

/// The child VP's VMCS region under VMX, which moves with the VP from CPU to CPU.
static mut VMCS: Region = Region([0; 1024]);

/// The VMCS region of the child's second VP under VMX, which runs into a #DB delivery loop.
static mut LOOP_VMCS: Region = Region([0; 1024]);

/// The frame that holds a child VP's record, with control block `B`.
#[repr(C, align(4096))]
struct Frame<B>(MaybeUninit<Record<B>>);

/// The child's statics that depend on the backend's control block, `B`: the frames of its VPs'
/// records, and the directory of its VPs: one partition, with VPs 0 and 1, once the bootstrap
/// processor has built them (`BUILT`).
pub struct Vps<B> {
    record: Frame<B>,
    loop_record: Frame<B>,
    directory: Option<Directory<Record<B>, Image>>,
}

impl<B> Vps<B> {
    const fn new() -> Self {
        Vps {
            record: Frame(MaybeUninit::uninit()),
            loop_record: Frame(MaybeUninit::uninit()),
            directory: None,
        }
    }
}

static mut VMX_VPS: Vps<Block> = Vps::new();

/// The frame of a VP's XSAVE area, which hv-vp's dispatch checks after each run. The smoke's host
/// switches no XSAVE state, so the area stays in the initial configuration that `park` gives it.
#[repr(C, align(4096))]
struct Area(XsaveArea);

static mut AREA: Area = Area([0; 4096]);

static mut LOOP_AREA: Area = Area([0; 4096]);

/// The frame of the VPs' CPUID table, which `park` leaves empty: the run answers the child's CPUID
/// from it (`hv_vp::child::cpuid_exit`), with the empty table's results.
#[repr(C, align(4096))]
struct Table(CpuidTable);

static mut TABLE: Table = Table(
    [const {
        CpuidEntry {
            leaf: 0,
            subleaf: 0,
            significant: false,
            result: [0; 4],
        }
    }; CPUID_ENTRIES],
);

static BUILT: AtomicBool = AtomicBool::new(false);

/// The child's code, at the start of its page: OUT E9h, AL; HLT; then CPUID in a loop.
const CHILD_CODE: [u8; 7] = [0xe6, 0xe9, 0xf4, 0x0f, 0xa2, 0xeb, 0xfc];

/// Where the first VP runs for `give_up`, and its code there: MOV AX, 1; then, at `SMOKE_HALT`,
/// JMP $.
const SPIN_IP: u64 = SMOKE_HALT - 3;
const SPIN_CODE: [u8; 5] = [0xb8, 0x01, 0x00, 0xeb, 0xfe];

/// Where the second VP's code and its interrupt table are in the code page. Its stack ends at the
/// page's end.
const LOOP_IP: u64 = 0x800;
const LOOP_IVT: u64 = 0x400;

/// The guest-physical address of the child's code page, which is its real-mode CS and SS base: VM
/// entry requires those bases to fit in 32 bits, and hv's image may be anywhere.
const CODE_GPA: u64 = 0x1000;

/// The second VP's code: MOV EAX, imm32, the linear address of its table's #DB entry, which `build`
/// fills in; MOV DR0, EAX; MOV EAX, F0001h, a 4-byte read or write breakpoint in DR0 (DR7's L0,
/// R/W0, and LEN0); MOV DR7, EAX; INT1, which raises #DB; JMP $. Each #DB's delivery reads the
/// entry, which raises #DB again, before the handler runs: a delivery loop, which would keep the
/// CPU for good without hv's bounds.
const LOOP_CODE: [u8; 21] = [
    0x66, 0xb8, 0, 0, 0, 0, 0x0f, 0x23, 0xc0, 0x66, 0xb8, 0x01, 0x00, 0x0f, 0x00, 0x0f, 0x23, 0xf8,
    0xf1, 0xeb, 0xfe,
];

/// The physical address of page `i`.
fn page(i: usize) -> u64 {
    // SAFETY: only the address is taken.
    physical(unsafe { &raw const PAGES[i] } as u64)
}

/// The linear address in hv's image of physical address `pa`, which is in hv's image.
fn linear(pa: u64) -> u64 {
    let va = &raw const PAGES as u64;
    pa.wrapping_add(va.wrapping_sub(physical(va)))
}

/// Records in hv's image, which hv reaches at their frames' linear addresses.
struct Image;

impl<B> Records<Record<B>> for Image {
    fn exec_page<T>(frame: u64) -> *mut T {
        linear(frame) as *mut T
    }

    unsafe fn take<T>(_: u64) -> Tracked<PointsTo<T>> {
        Tracked::assume_new()
    }
}

/// hv's side of the child's VPs that the smoke's runs reach: their blocks' filter, which each
/// dispatch asks for, and the run's CPUID answer, which asks hv's CPUs only for the XSAVE
/// components beyond SSE that the VP enables. The smoke's VPs keep XCR0 and IA32_XSS at reset, so
/// every other call here is a bug.
impl<B: ControlBlock> Blocks<B> for Image {
    fn child_filter() -> ChildFilter {
        FILTER
    }

    unsafe fn fresh(_: u64) -> B {
        stop::fatal(|| error!("child: the smoke builds its blocks itself"))
    }

    fn retire(_: B) {
        stop::fatal(|| error!("child: the smoke's VPs never go"))
    }

    fn forced() -> Intercepts {
        stop::fatal(|| error!("child: the smoke builds its blocks itself"))
    }

    fn read_root(_: u64, _: &mut HypercallPage) {
        stop::fatal(|| error!("child: the smoke's VPs have no run page"))
    }

    unsafe fn write_root(_: u64, _: &[u8]) {
        stop::fatal(|| error!("child: the smoke's VPs have no run page"))
    }

    unsafe fn write_root_word(_: &mut Stores, _: usize, _: u64) {
        stop::fatal(|| error!("child: the smoke's VPs have no run page"))
    }

    fn hypercall_instruction() -> [u8; 3] {
        stop::fatal(|| error!("child: the smoke's partition has no hypercall page"))
    }

    fn cpuid(leaf: u32, subleaf: u32) -> [u32; 4] {
        stop::fatal(|| {
            error!("child: the smoke's VPs ask no CPUID {leaf:#x}.{subleaf} of hv's CPUs")
        })
    }

    fn tsc() -> u64 {
        stop::fatal(|| error!("child: the smoke's VPs read no TSC"))
    }

    fn kick_runner(_: usize) {
        stop::fatal(|| error!("child: the smoke's partition has no APICs"))
    }

    fn defer_tsc_rearms(_: &[u64], _: RearmCpus) {
        stop::fatal(|| error!("child: the smoke's partition has no APICs"))
    }

    type Ram = DirectRam;

    fn ram() -> DirectRam {
        stop::fatal(|| error!("child: the smoke translates no address"))
    }
}

/// The children's filter, as hv builds every child's block with it (`hv_vp::switch::ChildFilter`),
/// where hv doesn't switch IA32_SPEC_CTRL: every port access goes to the VMM.
const FILTER: ChildFilter = ChildFilter { spec_ctrl: false };

/// What the smoke test needs of a backend beyond `Backend`. The bootstrap processor builds the
/// child before the children's statics exist, and under VMX before it shares what the CPUs'
/// processors share, so the test can't take its blocks from `Backend::children` and
/// `Backend::fresh`: the backend gives it the processor that runs the child on a CPU, the bits of
/// the child's nested table entries, fresh control blocks for its two VPs, and the statics that
/// hold the VPs.
pub trait SmokeBackend: Backend {
    /// A CPU's processor for the child's runs.
    type Processor: Processor<Block = Self::Block>;

    /// The bits of a nested table entry that maps the next table, and of the one that maps the
    /// child's code page, which the child may read, write, and execute.
    const TABLE: u64;
    const LEAF: u64;

    /// Runs `f` with the processor of `cpu` for the child's runs, and returns what `f` returns, or
    /// None where the backend runs no child on the CPU.
    ///
    /// # Safety
    ///
    /// `cpu` is the data of the CPU that runs this, and nothing else holds its processor. Under
    /// SVM, the CPU is the bootstrap processor, once its `svm::share` and `mitigation::share` have
    /// run, and before it builds its processor for the root (`svm::processor`).
    unsafe fn with<R>(cpu: &PerCpu, f: impl FnOnce(&mut Self::Processor) -> R) -> Option<R>;

    /// New control blocks for the child's two VPs, from the bootstrap processor, `processor`, each
    /// in the backend's frame for it, with the children's filter (`FILTER`).
    ///
    /// # Safety
    ///
    /// Only the bootstrap processor calls this, once, before any CPU runs the child.
    unsafe fn blocks(processor: &Self::Processor) -> [Self::Block; 2];

    /// The backend's statics for the child's VPs.
    fn vps() -> *mut Vps<Self::Block>;
}

impl SmokeBackend for Vmx {
    type Processor = Cpu;

    /// EPT's read, write, and execute access, and in the leaf, the write-back memory type, 6, in
    /// bits 5:3 (SDM Vol. 3C, §29.3.2).
    const TABLE: u64 = 0x7;
    const LEAF: u64 = 0x37;

    unsafe fn with<R>(cpu: &PerCpu, f: impl FnOnce(&mut Cpu) -> R) -> Option<R> {
        // SAFETY: as the caller guarantees.
        unsafe { cpu.vmx_mut() }.map(f)
    }

    unsafe fn blocks(vmx: &Cpu) -> [Block; 2] {
        let bitmaps = &raw mut BITMAPS;
        // SAFETY: as the caller guarantees, no CPU runs the child yet, so nothing reads the
        // bitmaps.
        unsafe { (*bitmaps).fill(&FILTER) };
        // SAFETY: the bitmaps don't change from now on, and they're in hv's image, at this address.
        // The children's filter makes the guest's writes of the x2APIC ICR exit, as every MSR
        // access that a child doesn't reach natively (`ChildFilter`), and as `Filter::new`
        // requires.
        let filter = unsafe { Filter::new(&*bitmaps, physical(bitmaps as u64)) };
        [&raw mut VMCS, &raw mut LOOP_VMCS].map(|region| {
            // SAFETY: as the caller guarantees, no CPU uses the VP's VMCS region yet, and this is
            // its only write before the bootstrap processor gives it to the hardware.
            unsafe { (*region).0[0] = vmx.caps().revision() };
            // SAFETY: the region is a frame of hv's image, which starts with the revision
            // identifier, and which nothing else uses from now on. Trusted premise
            // (`Handle::give`, through `VmcsRegion::new`): the permission covers the frame's 4 KiB
            // at its physical address, with the provenance of physical addresses, and the frame is
            // the VP's own, which nothing else in hv reaches, and which the bootstrap processor
            // gives the hardware once, as it calls this once (docs/TRUSTED.md, "The machine").
            let region = unsafe {
                VmcsRegion::new(
                    &percpu::handle(),
                    physical(region as u64),
                    Tracked::assume_new(),
                )
            };
            let (host, _) = vmx.host();
            Block::new(vmx.caps(), host, region, &filter, true)
        })
    }

    fn vps() -> *mut Vps<Block> {
        &raw mut VMX_VPS
    }
}

/// hv's side of the child's runs under backend `K`: no VMM inputs, no state that hv switches in
/// software (the child uses none of it), no windows (and no events: nothing asserts any in the
/// child's slot), translations that never change, NMIs that go to hv's NMI handler, and an empty
/// CPUID table, whose results the run answers CPUID with. It counts, in a dispatch, the CPUIDs that the run answered, the entries, and the exits
/// that reached the processor, and keeps the kind of the last of those exits.
struct Smoke<K> {
    cpuids: u32,
    entries: u32,
    exits: u32,
    last: Option<Exit>,
    backend: PhantomData<K>,
}

impl<K> Smoke<K> {
    fn new() -> Self {
        Smoke {
            cpuids: 0,
            entries: 0,
            exits: 0,
            last: None,
            backend: PhantomData,
        }
    }
}

/// The child's memory, which the smoke's run never fetches an instruction from: it reads nothing.
impl<K> RawReader for Smoke<K> {
    fn read(&self, _: u64) -> Option<u64> {
        None
    }
}

impl<K> Port for Smoke<K> {
    fn read_on<P: Processor>(&self, _: u64, _: &P) -> Option<u64> {
        None
    }
}

impl<K: SmokeBackend> Host<K::Block> for Smoke<K> {
    type Memory = Image;
    type Kicks = smp::VpKicks;

    fn inputs(&mut self, _: &Record<K::Block>) -> Option<Inputs> {
        Some(Inputs {
            fields: [(0, 0); MAX_FIELDS],
            len: 0,
            event: None,
        })
    }

    fn took(&mut self) {}

    // The smoke's VPs use none of the registers that hv switches itself, so it leaves the CPU's in place
    // around their runs, though `Host`'s contract says that it switches them. No proof is about it.
    fn enter(
        &mut self,
        _: &mut Record<K::Block>,
        _: Ghost<MsrRules>,
        _: &mut Tracked<Held>,
        _: &mut Tracked<RootHeld>,
    ) {
    }

    fn leave(
        &mut self,
        _: &mut Record<K::Block>,
        _: &mut Tracked<Held>,
        _: &mut Tracked<RootHeld>,
    ) {
    }

    fn publish(&mut self, _: &Record<K::Block>) {}

    // The smoke reads the dispatch's outcome itself, and the child has no run page to write.
    fn refused(&mut self) {}

    fn ended(&mut self, _: Stop, _: Option<u8>, _: u64, _: WakeSet) {}

    fn windows(&self) -> Windows {
        Windows {
            interrupt: false,
            class: 0,
            nmi: false,
        }
    }

    fn asked(&self, _: &mut Tracked<Calls>) -> Windows {
        self.windows()
    }

    /// No other CPU changes the child's tables, so what the CPU caches of them stays current.
    fn refresh<'a>(
        &mut self,
        _: u64,
        _: u64,
        _: Ghost<K::Block>,
        _: Tracked<&NestedRoot>,
        _: &'a mut CheckSlot,
        _: &mut Tracked<Calls>,
    ) -> Option<Tracked<Refreshed<'a>>> {
        Some(Tracked::assume_new())
    }

    fn tsc_offset(&self) -> u64 {
        0
    }

    // The smoke's children are stage A's, whose runs read no TSC and no run page.
    fn tsc(&self) -> u64 {
        0
    }

    // The smoke test's partition covers no MSR, so its run never reads the frequency either.
    fn tsc_frequency(&self) -> u64 {
        0
    }

    // Nor do they have an APIC timer of hv's, whose interrupts this would space out.
    fn nested(&self) -> bool {
        false
    }

    fn armed(&self) -> u64 {
        0
    }

    // The smoke's runs are short, and its CPUs aren't the root's yet, so neither the watchdog nor
    // the exit statistics follow them.
    fn entering(&mut self, _: &mut Tracked<Calls>) {
        self.entries += 1;
    }

    fn exited(&mut self, info: &ExitInfo, _: &mut Tracked<Calls>) {
        self.exits += 1;
        self.last = Some(info.exit);
        // The run answers every CPUID that reaches the processor (`hv_vp::child::cpuid_exit`).
        if info.exit == Exit::Cpuid {
            self.cpuids += 1;
        }
    }

    fn nmi(&mut self, _: &mut Tracked<Calls>) {
        // SAFETY: the loop calls this right after the NMI's exit, before anything unblocks NMIs.
        unsafe { K::take_nmi() };
    }

    // The smoke test's processors have no gate, and hv runs no root yet that it could owe anything.
    fn reopen(&mut self, _: &mut Tracked<Calls>) -> bool {
        true
    }

    fn covered(&self, _: u32, _: &mut Tracked<Calls>) -> bool {
        false
    }

    fn syscfg(&self) -> bool {
        stop::fatal(|| error!("child: the smoke's VPs access no SYSCFG"))
    }

    // The smoke test's partition covers no MSR, so its run never calls these.
    fn page_read(&self, _: u32, _: &mut Tracked<Calls>) -> u64 {
        0
    }

    fn page_msr(&mut self, _: u32, _: u64) -> bool {
        false
    }

    fn spurious(&mut self, _: u64, _: Rights) -> bool {
        false
    }

    fn malformed(&mut self, _: u64) -> bool {
        false
    }

    fn fast_call(&self, _: u16, _: &mut Tracked<Calls>) -> bool {
        false
    }

    fn xmm(&self) -> [u128; 6] {
        [0; 6]
    }

    fn read_input(&mut self, _: u64, _: u64, _: &mut [u8; 4096]) -> bool {
        false
    }

    fn features(&self) -> Features {
        // The child's memory reads nothing, so no fetch walks with these.
        Features {
            maxphyaddr: 52,
            page_1g: false,
            pse36: false,
            amd: false,
        }
    }

    fn xsetbv(&mut self, _: u64, _: &mut Tracked<Held>) {
        stop::fatal(|| error!("child: the smoke's VPs set no XCR0"))
    }

    fn clear_xss(&mut self, _: &mut Tracked<Held>) {
        stop::fatal(|| error!("child: the smoke's VPs write no IA32_XSS"))
    }

    fn has_ibpb(&self) -> bool {
        stop::fatal(|| error!("child: the smoke's VPs access no IA32_PRED_CMD"))
    }

    fn ibpb(&mut self, _: &mut Tracked<Calls>) {
        stop::fatal(|| error!("child: the smoke's VPs write no IA32_PRED_CMD"))
    }
}

/// Builds the child on the bootstrap processor, `processor`: its nested tables, which map
/// guest-physical `CODE_GPA` to its code page, and its two VPs, each with its control block and its
/// record, idle in partition 0's slots 0 and 1 of the directory. The first runs the code at the
/// page's start, and the second the delivery loop at `LOOP_IP`, with its interrupt table at
/// `LOOP_IVT` and its stack at the page's end.
fn build<K: SmokeBackend>(processor: &K::Processor) {
    let code = page(CODE);
    let entries = [
        (PML4, (CODE_GPA >> 39) & 0x1ff, page(PDPT) | K::TABLE),
        (PDPT, (CODE_GPA >> 30) & 0x1ff, page(PD) | K::TABLE),
        (PD, (CODE_GPA >> 21) & 0x1ff, page(PT) | K::TABLE),
        (PT, (CODE_GPA >> 12) & 0x1ff, code | K::LEAF),
    ];
    let pages = &raw mut PAGES;
    for (table, index, entry) in entries {
        // SAFETY: only the bootstrap processor writes the pages, before any CPU runs the child.
        unsafe { (*pages)[table].0[index as usize] = entry };
    }
    // SAFETY: as above.
    let bytes = unsafe { &mut *(&raw mut (*pages)[CODE]).cast::<[u8; 4096]>() };
    bytes[..CHILD_CODE.len()].copy_from_slice(&CHILD_CODE);
    let at = SPIN_IP as usize;
    bytes[at..at + SPIN_CODE.len()].copy_from_slice(&SPIN_CODE);
    let at = LOOP_IP as usize;
    bytes[at..at + LOOP_CODE.len()].copy_from_slice(&LOOP_CODE);
    let entry = (CODE_GPA + LOOP_IVT + 4) as u32;
    bytes[at + 2..at + 6].copy_from_slice(&entry.to_le_bytes());
    // SAFETY: as above.
    let [first, looping] = unsafe { K::blocks(processor) };
    let directory = Directory::new(
        1,
        crate::percpu::cpus().len() as u64,
        crate::world::msr_rules::<K>(),
        K::OWN_VP_TAGS,
    );
    let vps = K::vps();
    // SAFETY: only the addresses are taken.
    let (record, loop_record) = unsafe { (&raw mut (*vps).record, &raw mut (*vps).loop_record) };
    let first = child_block::<K>(processor, first, 0);
    park(&directory, 0, record, &raw mut AREA, first);
    let mut looping = child_block::<K>(processor, looping, 1);
    looping.set_reg(Reg::Rip, LOOP_IP);
    looping.set_reg(Reg::Base(Segment::Ss), CODE_GPA);
    looping.set_reg(Reg::Gpr(4), 0x1000);
    looping.set_reg(Reg::IdtrBase, CODE_GPA + LOOP_IVT);
    looping.set_reg(Reg::IdtrLimit, 0x3ff);
    park(&directory, 1, loop_record, &raw mut LOOP_AREA, looping);
    // SAFETY: only the bootstrap processor writes the directory, before any CPU reads it.
    unsafe { (*vps).directory = Some(directory) };
    BUILT.store(true, Ordering::Release);
}

/// The control block of the child's VP `vp`, `block`, new from the backend, on the bootstrap
/// processor, `processor`: with the child's nested tables, the VP's tag, which CreateVp would give
/// it (`hv_vp::tags::child_vp_tag`), forced intercepts, HLT exiting, which a CPU may allow without
/// forcing it, and hv's ownership of its CR0 and CR4 bits, in real mode with its code segment at
/// `CODE_GPA`.
fn child_block<K: SmokeBackend>(
    processor: &K::Processor,
    mut block: K::Block,
    vp: u32,
) -> K::Block {
    // hv labels these nested tables as its guests' tables, and as a child's, and the code page that
    // they map as shared with that child, so that the child may reach it (`Labels::allowed`).
    block.set_translation(page(PML4), child_vp_tag(K::OWN_VP_TAGS, 0, vp));
    // The child's HLT must exit, as `run` expects.
    block.set_intercepts(
        Intercepts {
            nmi: true,
            hlt: true,
            ..processor.capabilities().forced
        }
        .for_child(),
    );
    let owned = |mask| Owned { mask, shadow: 0 };
    block.set_cr_ownership(owned(OWNED_CR0), owned(OWNED_CR4));
    block.set_reg(Reg::Cr4, block.reg(Reg::Cr4) | CHILD_MCE);
    block.set_reg(Reg::Base(Segment::Cs), CODE_GPA);
    block
}

/// Puts the VP of control block `block`, with its record in frame `record` and its XSAVE area in
/// frame `area`, idle in slot `i` of partition 0 of `directory`.
fn park<B: ControlBlock>(
    directory: &Directory<Record<B>, Image>,
    i: u64,
    record: *mut Frame<B>,
    area: *mut Area,
    block: B,
) {
    // SAFETY: the frame is the VP's area, and nothing reads it yet.
    unsafe { (*area).0 = reset_area(RESET_FEATURES) };
    // The smoke's VPs have no run page, and share the empty CPUID table, which nothing writes.
    let record_of = Record::new(
        block,
        Tracked::assume_new(),
        [0; 2],
        physical(area as u64),
        Tracked::assume_new(),
        physical(&raw const TABLE as u64),
        Tracked::assume_new(),
        false,
    );
    // SAFETY: the frame is the record's, and nothing reads it yet.
    unsafe { (*record).0.write(record_of) };
    let slot = directory.slot(0, i);
    // The record's frame holds the record, and the directory owns it from now on.
    let Ok((vp, ..)) = slot.create(physical(record as u64), Tracked::assume_new()) else {
        stop::fatal(|| error!("child: slot {i} isn't empty"));
    };
    slot.park(vp);
}

/// The directory, once the bootstrap processor built it.
fn directory<K: SmokeBackend>() -> &'static Directory<Record<K::Block>, Image> {
    if !BUILT.load(Ordering::Acquire) {
        stop::fatal(|| error!("child: the child isn't built"));
    }
    let vps = K::vps();
    // SAFETY: the directory doesn't change once built.
    match unsafe { &(*vps).directory } {
        Some(d) => d,
        None => stop::fatal(|| error!("child: no directory")),
    }
}

/// What a dispatch did: why hv stopped, how many CPUIDs hv answered, the kind of the last exit that
/// reached the processor, if any did, whether its last entry ran the VP, which then exited for
/// an exception, how many times it flushed a VP's tag (VMX: INVVPID), what its last entry gave up,
/// and the RIP of a VP that shut down.
#[derive(Clone, Copy, Debug)]
struct Ran {
    stop: Stop,
    cpuids: u32,
    last: Option<Exit>,
    by_exception: bool,
    vp_flushes: u32,
    given_up: Option<GivenUp>,
    shut_at: Option<u64>,
}

/// The flushes of VP tags that the test's dispatches made, on every CPU.
static VP_FLUSHES: AtomicU32 = AtomicU32::new(0);

/// A CPU's processor for the child's runs, `inner`, for one dispatch, which counts the flushes of
/// VP tags that the dispatch makes, and passes everything on.
struct Counted<'a, P> {
    inner: &'a mut P,
    vp_flushes: u32,
}

impl<P: Processor> Processor for Counted<'_, P> {
    type Block = P::Block;
    type EntryCaps = P::EntryCaps;

    type Run = P::Run;
    type On = P::On;

    fn capabilities(&self) -> Caps {
        self.inner.capabilities()
    }

    fn spec_ctrl_switched(&self) -> bool {
        self.inner.spec_ctrl_switched()
    }

    fn check(&self, block: &P::Block) -> bool {
        self.inner.check(block)
    }

    fn load(&mut self, block: &mut P::Block) {
        self.inner.load(block);
    }

    fn clear(&mut self, block: &mut P::Block) {
        self.inner.clear(block);
    }

    fn enter(
        &mut self,
        block: &mut P::Block,
        check: Tracked<Refreshed<'_>>,
        held: &mut Tracked<Held>,
    ) -> ExitInfo {
        self.inner.enter(block, check, held)
    }

    fn given_up(&self) -> Option<GivenUp> {
        self.inner.given_up()
    }

    fn flush(&mut self, f: Flush) {
        if let Flush::Vp(_) = f {
            self.vp_flushes += 1;
        }
        self.inner.flush(f);
    }
}

/// Dispatches the child's VP `vp` on the CPU with index `index`, `processor`, which remembers the
/// children that it ran in `binding`, and says what the dispatch did.
fn go_vp<K: SmokeBackend>(
    index: u32,
    processor: &mut K::Processor,
    binding: &mut Binding,
    vp: u64,
) -> Ran {
    let directory = directory::<K>();
    let slot = directory.slot(0, vp);
    let mut host = Smoke::<K>::new();
    let mut counted = Counted {
        inner: processor,
        vp_flushes: 0,
    };
    // The child is partition 0, and `vp` one of its two VPs.
    let bus = ApicBus::new(directory, 0, vp as u8, binding.cpu, &smp::VpKicks);
    let (outcome, shut, _) = dispatch(
        &mut counted,
        binding,
        &bus,
        &mut host,
        directory.msr_rules(),
        Ghost::assume_new(),
        &mut hv_virt::flush::check_slot(Ghost::assume_new()),
        &mut Tracked::assume_new(),
        &mut Tracked::assume_new(),
        &mut Tracked::assume_new(),
    );
    VP_FLUSHES.fetch_add(counted.vp_flushes, Ordering::Relaxed);
    let shut_at = shut.map(|claim| {
        let rip = claim.get().block.reg(Reg::Rip);
        let _token = slot.park_shut(claim, Tracked::assume_new());
        rip
    });
    match outcome {
        Ok(stop) => Ran {
            stop,
            cpuids: host.cpuids,
            last: host.last,
            by_exception: host.entries == host.exits
                && matches!(host.last, Some(Exit::Exception { .. })),
            vp_flushes: counted.vp_flushes,
            given_up: counted.given_up(),
            shut_at,
        },
        Err(refused) => stop::fatal(|| error!("child: CPU {index}: refused: {refused:?}")),
    }
}

/// Dispatches the child's first VP, as `go_vp` does.
fn go<K: SmokeBackend>(index: u32, processor: &mut K::Processor, binding: &mut Binding) -> Ran {
    go_vp::<K>(index, processor, binding, 0)
}

/// Whether hv stopped for `expected`, for an exit whatever its reason code, which is the
/// backend's.
fn stopped_for(stop: Stop, expected: Stop) -> bool {
    match (stop, expected) {
        (Stop::Exit(info), Stop::Exit(want)) => {
            ExitInfo {
                reason: want.reason,
                ..info
            } == want
        }
        _ => stop == expected,
    }
}

/// Dispatches the child's VP until hv returns for something other than a physical interrupt, a
/// held-back entry, or a second NMI in a row, and checks that it's `expected`. A return that
/// `expected` names as `Interrupted` counts only after `HANDLED_LIMIT` CPUIDs, the bound that it
/// checks: an NMI's exit counts towards it too, and leaves fewer.
fn expect<K: SmokeBackend>(
    index: u32,
    processor: &mut K::Processor,
    binding: &mut Binding,
    expected: Stop,
) -> Stop {
    for _ in 0..16 {
        let ran = go::<K>(index, processor, binding);
        let stop = ran.stop;
        let early = stop == Stop::Interrupted
            && (expected != Stop::Interrupted || ran.cpuids < HANDLED_LIMIT);
        if !early {
            if !stopped_for(stop, expected) {
                stop::fatal(|| error!("child: CPU {index}: {ran:?}, expected {expected:?}"));
            }
            return stop;
        }
    }
    stop::fatal(|| error!("child: CPU {index}: interrupted again and again"))
}

/// The VMM's part of an exit for it: it completes the instruction that exited, from CPU `me`.
fn complete_for_vmm<K: SmokeBackend>(me: u32, info: ExitInfo) {
    let slot = directory::<K>().slot(0, 0);
    let Ok(mut vp) = slot.hold(u64::from(me)) else {
        stop::fatal(|| error!("child: the VP isn't idle"));
    };
    complete(&mut vp.get_mut().block, info.insn_len);
    slot.park(vp);
}

/// Runs `stage` on the CPU whose data is `cpu`, with the CPU's index, its processor for the child's
/// runs (`SmokeBackend::with`), and a binding of its own, which remembers the children that the
/// processor ran. Stops hv where the backend runs no child on the CPU.
///
/// # Safety
///
/// As for `SmokeBackend::with`.
unsafe fn on<K: SmokeBackend>(
    cpu: &PerCpu,
    stage: impl FnOnce(u32, &mut K::Processor, &mut Binding),
) {
    let index = cpu.index;
    let mut binding = Binding {
        cpu: u64::from(index),
        last: None,
    };
    // SAFETY: as the caller guarantees.
    let ran = unsafe { K::with(cpu, |processor| stage(index, processor, &mut binding)) };
    if ran.is_none() {
        stop::fatal(|| error!("child: CPU {index}: {} runs no child here", K::NAME));
    }
}

/// Builds the child on the bootstrap processor, `cpu`, and dispatches it there: until its port
/// access, until its HLT, and then until hv has handled 64 exits in a row.
///
/// # Safety
///
/// `cpu` is the bootstrap processor's data, and `SmokeBackend::with`'s conditions hold.
pub unsafe fn run<K: SmokeBackend>(cpu: &PerCpu) {
    // SAFETY: as the caller guarantees.
    unsafe { on::<K>(cpu, first_runs::<K>) };
}

/// `run`'s dispatches, on the CPU with index `index`, `processor`, which `binding` describes.
fn first_runs<K: SmokeBackend>(index: u32, processor: &mut K::Processor, binding: &mut Binding) {
    build::<K>(processor);
    let io = expect::<K>(index, processor, binding, Stop::Exit(port_exit()));
    if let Stop::Exit(info) = io {
        complete_for_vmm::<K>(index, info);
    }
    info!("child: CPU {index}: exit for the VMM: port E9h");
    let hlt = ExitInfo {
        exit: Exit::Hlt,
        insn_len: 1,
        interrupted: None,
        // `expect` leaves the reason code out.
        reason: 0,
    };
    expect::<K>(index, processor, binding, Stop::Exit(hlt));
    info!("child: CPU {index}: exit for the VMM: HLT");
    rejoin::<K>(index, processor, binding);
}

/// The child's port write as its exit reports it.
fn port_exit() -> ExitInfo {
    ExitInfo {
        exit: Exit::PortIo {
            port: 0xe9,
            size: 1,
            write: true,
            string: false,
            rep: false,
        },
        insn_len: 2,
        interrupted: None,
        // `expect` leaves the reason code out.
        reason: 0,
    }
}

/// Dispatches the child on the CPU with index `index`, `processor`, where it loops on CPUID, and
/// checks that hv returns after 64 exits that it handled.
fn rejoin<K: SmokeBackend>(index: u32, processor: &mut K::Processor, binding: &mut Binding) {
    expect::<K>(index, processor, binding, Stop::Interrupted);
    info!("child: CPU {index}: back after {HANDLED_LIMIT} exits that hv handled");
}

/// Dispatches the child on `cpu` as it starts, or on the bootstrap processor once the APs are
/// online, so the VP migrates to it, and checks that hv returns after 64 exits that it handled.
///
/// # Safety
///
/// As for `SmokeBackend::with`.
pub unsafe fn migrate<K: SmokeBackend>(cpu: &PerCpu) {
    // SAFETY: as the caller guarantees.
    unsafe { on::<K>(cpu, rejoin::<K>) };
}

/// The vector of the interrupt that the CPU sends itself while the child runs.
const VECTOR: u32 = 0xef;

/// The first of the x2APIC's interrupt-request registers, 32 vectors each.
const IRR_MSR: u32 = 0x820;

/// Whether `VECTOR` waits in this CPU's local APIC.
fn requested() -> bool {
    // SAFETY: in x2APIC mode the interrupt-request registers are read-only MSRs.
    let irr = unsafe { msr::read(IRR_MSR + VECTOR / 32) };
    irr & (1 << (VECTOR % 32)) != 0
}

/// Sends `cpu` a fixed interrupt, which waits while hv runs with interrupts disabled, and then
/// dispatches the child: the interrupt ends the run at its first entry, and since hv doesn't
/// acknowledge interrupts on exits, it still waits in the local APIC afterwards, for the root to
/// take when hv enters it.
///
/// # Safety
///
/// As for `migrate`.
pub unsafe fn interrupt<K: SmokeBackend>(cpu: &PerCpu) {
    // SAFETY: as the caller guarantees.
    unsafe { on::<K>(cpu, interrupt_runs::<K>) };
}

/// `interrupt`'s dispatches, on the CPU with index `index`, `processor`, which `binding` describes.
fn interrupt_runs<K: SmokeBackend>(
    index: u32,
    processor: &mut K::Processor,
    binding: &mut Binding,
) {
    // A fixed interrupt to this CPU itself: the self shorthand, level assert, and the vector.
    apic::send(Icr((1 << 18) | (1 << 14) | u64::from(VECTOR)));
    while !requested() {
        hv_intrinsics::cpu::pause();
    }
    // An entry that the gate held back left nothing behind but the interrupt: try again.
    let mut ran = go::<K>(index, processor, binding);
    let mut flushes = ran.vp_flushes;
    for _ in 0..16 {
        if ran.stop != Stop::Interrupted || ran.last.is_some() {
            break;
        }
        ran = go::<K>(index, processor, binding);
        flushes += ran.vp_flushes;
    }
    // The run's only exit must be the interrupt's, with no CPUID answered first.
    if ran.stop != Stop::Interrupted
        || ran.last != Some(Exit::ExternalInterrupt)
        || ran.cpuids != 0
        || !requested()
    {
        stop::fatal(|| error!("child: CPU {index}: {ran:?} with the interrupt sent"));
    }
    info!("child: CPU {index}: a physical interrupt ended the run, and waits for the root");
    // The first VP last ran on this CPU, and nothing set its registers since, so under a VP tag of
    // its own, its return here needs no flush of the tag. Under the children's shared one it takes
    // one: the second VP ran here since, unless TCG skipped its loop, and the stage's binding is new
    // (`on`).
    info!(
        "child: CPU {index}: the first VP's return here flushed its VP tag {flushes} times; the \
         test's dispatches flushed VP tags {} times",
        VP_FLUSHES.load(Ordering::Relaxed)
    );
}

/// How many times the bootstrap processor dispatches the second VP, in its #DB delivery loop.
const LOOP_RUNS: u32 = 3;

/// DR6's B0: DR0's breakpoint was hit.
const DR6_B0: u64 = 1 << 0;

/// CPUID 4000_0000H's signature under QEMU's TCG, "TCGTCGTCGTCG", in EBX, ECX, and EDX.
const TCG_SIGNATURE: [u32; 3] = [0x5447_4354, 0x4354_4743, 0x4743_5447];

/// Whether QEMU's TCG runs hv: a hypervisor runs it (CPUID.01H:ECX[31]), with TCG's signature.
fn tcg() -> bool {
    let leaf = hv_intrinsics::cpu::cpuid(0x4000_0000, 0);
    hv_intrinsics::cpu::cpuid(1, 0).ecx & (1 << 31) != 0
        && [leaf.ebx, leaf.ecx, leaf.edx] == TCG_SIGNATURE
}

/// Dispatches the child's second VP on `cpu`, which ends up in a #DB delivery loop: each #DB that
/// hv reflects raises another as the processor delivers it. Each dispatch must still return the CPU
/// to the root, through hv's bounds: after a reflected exception that interrupted a delivery, or
/// after 64 exits that hv handled. `LOOP_RUNS` dispatches that those bounds ended must come back,
/// and DR6 then shows the breakpoint's hits. QEMU's TCG, which runs only SVM's guests, loses a #DB
/// that hv reflects into such a delivery, and runs the child on without another exit, so the loop
/// doesn't run there.
///
/// # Safety
///
/// As for `migrate`.
pub unsafe fn delivery_loop<K: SmokeBackend>(cpu: &PerCpu) {
    if tcg() {
        info!(
            "child: CPU {}: no #DB delivery loop under QEMU's TCG, which loses its deliveries",
            cpu.index
        );
        return;
    }
    // SAFETY: as the caller guarantees.
    unsafe { on::<K>(cpu, loop_runs::<K>) };
}

/// `delivery_loop`'s dispatches, on the CPU with index `index`, `processor`, which `binding`
/// describes.
fn loop_runs<K: SmokeBackend>(index: u32, processor: &mut K::Processor, binding: &mut Binding) {
    // A physical interrupt, a held-back entry, or a second NMI in a row can end a dispatch too: only
    // the dispatches that ended after an exception's exit count, and the others go again.
    let mut runs = 0;
    for _ in 0..LOOP_RUNS * 16 {
        let ran = go_vp::<K>(index, processor, binding, 1);
        if ran.stop != Stop::Interrupted {
            stop::fatal(|| error!("child: CPU {index}: the delivery loop stopped with {ran:?}"));
        }
        if ran.by_exception {
            runs += 1;
            if runs == LOOP_RUNS {
                break;
            }
        }
    }
    if runs < LOOP_RUNS {
        stop::fatal(|| error!("child: CPU {index}: the delivery loop's runs were cut short"));
    }
    let slot = directory::<K>().slot(0, 1);
    let Ok(mut vp) = slot.hold(u64::from(index)) else {
        stop::fatal(|| error!("child: the looping VP isn't idle"));
    };
    let (dr6, rsp) = (
        vp.get_mut().block.reg(Reg::Dr6),
        vp.get_mut().block.reg(Reg::Gpr(4)),
    );
    slot.park(vp);
    if dr6 & DR6_B0 == 0 {
        stop::fatal(|| error!("child: CPU {index}: no breakpoint hit, DR6 {dr6:#x}"));
    }
    // Each delivery that completed pushed 6 bytes from the stack's top, at the page's end.
    let deliveries = 0x1000u64.wrapping_sub(rsp) / 6;
    info!(
        "child: CPU {index}: a #DB delivery loop returned to the root {LOOP_RUNS} times, after \
         {deliveries} deliveries"
    );
}

/// How long CPU 1 gets to say that hv took its kicks, in microseconds: far longer than a busy host
/// leaves a vCPU waiting.
const KICK_US: u64 = 10_000_000;

/// Whether the bootstrap processor wants CPU 1's kicks (`give_up`).
static WANTED: AtomicBool = AtomicBool::new(false);

/// Whether hv has taken all of CPU 1's kicks, and it sends no more.
static TAKEN: AtomicBool = AtomicBool::new(false);

/// CPU 1's part in `give_up`, once it's online: it kicks the bootstrap processor while that wants
/// it, and waits each time until hv has taken the kick.
pub fn kick(cpu: &PerCpu) {
    if cpu.index != 1 {
        return;
    }
    while !WANTED.load(Ordering::Acquire) {
        hv_intrinsics::cpu::pause();
    }
    while WANTED.load(Ordering::Acquire) {
        // Far longer than the bootstrap processor takes to enter the child, which spins at once.
        tsc::delay(1_000);
        smp::send(&percpu::cpus()[0], smp::kind::PING);
    }
    TAKEN.store(true, Ordering::Release);
}

/// Has hv give up the exit of a kick's NMI on `cpu`, the bootstrap processor (#3249): the child spins
/// at `SMOKE_HALT`, CPU 1 kicks this CPU, and hv-vmx reads a halted child from the state that the
/// kick's exit saves. No child of hv's halts, since its HLT exits, so hv-vmx refuses that state
/// (`child_kept`) and puts back the one from before the entry, and hv shuts the VP down. The exit
/// consumed the NMI, so hv must still take the kick, or no other would reach the CPU. Under SVM, an
/// NMI's exit leaves the NMI pending, so this is for VMX alone.
///
/// # Safety
///
/// As for `migrate`.
pub unsafe fn give_up(cpu: &PerCpu) {
    // SAFETY: as the caller guarantees.
    unsafe { on::<Vmx>(cpu, given_up_runs) };
}

/// `give_up`'s dispatches, on the CPU with index `index`, `processor`, which `binding` describes.
fn given_up_runs(index: u32, processor: &mut Cpu, binding: &mut Binding) {
    // SAFETY: the local APIC is in x2APIC mode, where this is an MSR.
    let priority = unsafe { msr::read(apic::TPR_MSR) };
    // SAFETY: as above. This priority holds back the interrupt that waits for the root (`interrupt`),
    // which would end the run first, and hv needs no other here.
    unsafe { msr::write(apic::TPR_MSR, 0xf0) };
    WANTED.store(true, Ordering::Release);
    let slot = directory::<Vmx>().slot(0, 0);
    let mut tries = 0;
    let ran = loop {
        let Ok(mut vp) = slot.hold(u64::from(index)) else {
            stop::fatal(|| error!("child: the VP isn't idle"));
        };
        vp.get_mut().block.set_reg(Reg::Rip, SPIN_IP);
        slot.park(vp);
        let ran = go::<Vmx>(index, processor, binding);
        // After a kick that comes before the child spins, the run goes on, and the next one finds the
        // child there. A second one in a row before that ends the run: try again.
        tries += 1;
        if ran.stop != Stop::Interrupted || tries == 16 {
            break ran;
        }
    };
    WANTED.store(false, Ordering::Release);
    // SAFETY: as above, and this is the priority that the CPU had.
    unsafe { msr::write(apic::TPR_MSR, priority) };
    // The VP is back where it entered, not where the exit found it.
    if ran.stop != Stop::Shutdown
        || ran.given_up != Some(GivenUp::Nmi)
        || ran.shut_at != Some(SPIN_IP)
    {
        stop::fatal(|| error!("child: CPU {index}: {ran:?}, where a kick finds the child halted"));
    }
    info!(
        "child: CPU {index}: hv gave up an NMI's exit, which saved a halted child, and shut the VP \
         down"
    );
    if !tsc::wait(KICK_US, || TAKEN.load(Ordering::Acquire)) {
        stop::fatal(|| error!("child: CPU {index}: that NMI was a kick, and hv lost it"));
    }
    info!("child: CPU {index}: that NMI was a kick, and hv took it");
}
