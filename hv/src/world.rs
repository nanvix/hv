// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The world switch's glue (docs/architecture/partitions-and-world-switch.md): the directory of the
//! children's VPs, which the partition table's VP calls and DispatchVp share, where hv reaches the
//! frames of its pool that hold the VPs' records and the areas that the records name, the parts of
//! a new child VP that only hv's backend knows: its control block, with the children's shared
//! intercept filter, under VMX here and under SVM in `svm`, DispatchVp itself (`dispatch`), and,
//! under SVM, a child's memory for hv-svm's instruction fetch (`fetch`).
//!
//! hv builds the directory once at boot, before the partition table starts, and keeps it for good
//! (`start`): a call reads it without the table's lock, and its slots outlive the VPs. With it, hv
//! takes each CPU's area for the root's XSAVE state while a child runs.

mod dispatch;
pub mod fetch;
pub(crate) mod svm;

use core::cell::UnsafeCell;
use core::marker::PhantomData;
use core::ptr;
use core::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering};

use hv_abi::boot::PAGE_SIZE;
use hv_abi::tlfs;
use hv_hwspec::vmx::host::VmcsHost;
use hv_hypercall::page::Page;
use hv_intrinsics::cpu::{cpuid, read_tsc};
use hv_paging::hv::DIRECT_BASE;
use hv_paging::mem::DirectRam;
use hv_partition::ports::Stores;
use hv_virt::caps::{Intercepts, Native};
use hv_vmx::block::Block;
use hv_vmx::caps::{Caps, discover};
use hv_vmx::cpu::{Region, copy_host, read_raw};
use hv_vmx::filter::{Bitmaps, Filter};
use hv_vmx::vmcs::VmcsRegion;
use hv_vp::directory::rearm::RearmCpus;
use hv_vp::directory::slot::MAX_CPUS;
use hv_vp::directory::{Directory, MAX_PARTITIONS, Records};
use hv_vp::exits::MsrRules;
use hv_vp::record::Record;
use hv_vp::switch::{CHILD_XSTATE, ChildFilter};
use hv_vp::tags::LAST_VP_TAG;
use hv_vp::vps::Blocks;
use vstd::prelude::Tracked;
use vstd::raw_ptr::PointsTo;

pub use self::dispatch::dispatch_vp;
pub(crate) use self::dispatch::{page_msr, park_shut};
use crate::backend::{Backend, Svm, Vmx};
use crate::log::error;
use crate::{memory, mitigation, percpu, stop, vmx};

/// The directory of the children's VPs, with backend `K`'s control blocks.
pub type Vps<K> = Directory<Record<<K as Backend>::Block>, Frames<K>>;

/// Where hv reaches the frames of its pool: through its direct map, at their physical addresses,
/// for the records of VPs that run with backend `K`.
pub struct Frames<K>(PhantomData<fn() -> K>);

// A VP's record fits the pool frame that hv-vp takes for it (`Records::take`), under either
// backend.
const _: () = assert!(size_of::<Record<<Vmx as Backend>::Block>>() as u64 <= PAGE_SIZE);
const _: () = assert!(size_of::<Record<<Svm as Backend>::Block>>() as u64 <= PAGE_SIZE);

impl<K: Backend> Records<Record<K::Block>> for Frames<K> {
    fn exec_page<T>(frame: u64) -> *mut T {
        memory::virt(frame).cast()
    }

    unsafe fn take<T>(_: u64) -> Tracked<PointsTo<T>> {
        // Each type that hv-vp takes a frame for fits the frame.
        const { assert!(size_of::<T>() as u64 <= PAGE_SIZE) };
        Tracked::assume_new()
    }
}

impl<K: Backend> Blocks<K::Block> for Frames<K> {
    fn child_filter() -> ChildFilter {
        match children::<K>() {
            Some(parts) => K::exits(parts),
            None => stop::fatal(|| error!("world: a child's VP without {}", K::NAME)),
        }
    }

    unsafe fn fresh(region: u64) -> K::Block {
        let Some(parts) = children::<K>() else {
            stop::fatal(|| error!("world: a child's VP without {}", K::NAME));
        };
        // SAFETY: as the caller guarantees.
        unsafe { K::fresh(parts, region) }
    }

    fn retire(b: K::Block) {
        K::retire(b);
    }

    fn forced() -> Intercepts {
        match children::<K>() {
            Some(parts) => K::forced(parts),
            None => stop::fatal(|| error!("world: a child's VP without {}", K::NAME)),
        }
    }

    fn read_root(page: u64, out: &mut Page) {
        let source = memory::virt(page << 12).cast::<u64>();
        let (words, _) = out.as_chunks_mut::<8>();
        for (i, word) in words.iter_mut().enumerate() {
            // SAFETY: the page is root RAM, which hv's direct map maps: the partition table's lock
            // keeps it the VP's run page meanwhile. The root may write it, so each word is read
            // once.
            let value = unsafe { source.add(i).read_volatile() };
            *word = value.to_le_bytes();
        }
    }

    unsafe fn write_root(page: u64, bytes: &[u8]) {
        if bytes.len() > PAGE_BYTES {
            stop::fatal(|| error!("world: a write of {} bytes to a root page", bytes.len()));
        }
        let target = memory::virt(page << 12);
        for (i, byte) in bytes.iter().enumerate() {
            // SAFETY: the caller vouches that the page is root RAM, which hv's direct map maps, and
            // the bytes fit in it. The root may read them meanwhile, so each is stored once.
            unsafe { target.add(i).write_volatile(*byte) };
        }
    }

    unsafe fn write_root_word(stores: &mut Stores, index: usize, value: u64) {
        if index >= PAGE_BYTES / 8 {
            stop::fatal(|| error!("world: a store to word {index} of a root page"));
        }
        let target = memory::virt(stores.page() << 12).cast::<u64>();
        // SAFETY: the caller vouches that the page is root RAM, which hv's direct map maps, at a
        // page-aligned address, and the word is in it. The child's VPs may read the page
        // meanwhile, so the word is stored once, whole, in the order of the caller's stores, which
        // x86's store order keeps.
        unsafe { target.add(index).write_volatile(value) };
    }

    fn hypercall_instruction() -> [u8; 3] {
        if mitigation::amd() {
            tlfs::VMMCALL
        } else {
            tlfs::VMCALL
        }
    }

    fn cpuid(leaf: u32, subleaf: u32) -> [u32; 4] {
        if !GLOBAL.recorded.load(Ordering::Acquire) {
            stop::fatal(|| error!("world: CPUID {leaf:#x}.{subleaf} before the directory starts"));
        }
        // SAFETY: the results never change once recorded.
        let results = unsafe { &*GLOBAL.cpuid.get() };
        let subleaf = if leaf == 7 || leaf == 0xd { subleaf } else { 0 };
        HOST_LEAVES
            .iter()
            .position(|&query| query == (leaf, subleaf))
            .map_or([0; 4], |k| results[k])
    }

    fn tsc() -> u64 {
        read_tsc()
    }

    fn kick_runner(cpu: usize) {
        hv_shootdown::partition::Kick::kick(&crate::smp::VpKicks, cpu);
    }

    fn defer_tsc_rearms(words: &[u64], _: RearmCpus) {
        crate::hypercall::defer_tsc_rearms(words);
    }

    type Ram = DirectRam;

    fn ram() -> DirectRam {
        // SAFETY: hv's direct map, whose base is page-aligned, maps all RAM. A walk reads a child's
        // memory only where the child's address space maps it, under the partition table's lock,
        // which keeps those frames the child's until the call ends.
        unsafe { DirectRam::new(DIRECT_BASE) }
    }
}

/// The bytes of a page.
const PAGE_BYTES: usize = 4096;

/// What every child VP's control block shares under VMX (`Vmx::Children`): the VMX capabilities of
/// the bootstrap processor, its host state, which every entry overwrites with the entering
/// processor's, the children's intercept filter, with the policy that its bitmaps were filled
/// from, which DispatchVp asks which MSRs' accesses exit, and the exits that every CPU forces.
pub struct Children {
    caps: Caps,
    host: VmcsHost,
    filter: Filter,
    exits: ChildFilter,
    forced: Intercepts,
}

/// The children's I/O and MSR bitmaps (`hv_vp::switch::ChildFilter`).
static mut BITMAPS: Bitmaps = Bitmaps {
    io: [0; 1024],
    msr: [0; 512],
};

/// VMX's `Backend::fresh`: a new control block for a child's VP in the frame at physical address
/// `region`, which it gives the hardware as the block's VMCS region, from what the children's
/// blocks share (`parts`).
///
/// # Safety
///
/// `region` is a frame that the caller just took from hv's pool for the block.
pub(crate) unsafe fn vmx_fresh(parts: &Children, region: u64) -> Block {
    let vmcs = memory::virt(region).cast::<Region>();
    // SAFETY: the caller took the frame from hv's pool for the block, so nothing else uses it,
    // and hv's direct map reaches it.
    unsafe {
        vmcs.write(Region([0; 1024]));
        (*vmcs).0[0] = parts.caps.revision();
    }
    // SAFETY: the frame is hv's, and starts with the revision identifier, and the caller took it
    // from hv's pool for the block, which alone uses it from now on. Trusted premise
    // (`Handle::give`, through `VmcsRegion::new`): the permission covers the frame's 4 KiB at
    // `region`, with the provenance of physical addresses, and nothing else uses the frame while
    // the hardware owns it. The block takes the region back from the hardware as its VP goes
    // (`Block::retire`, through `Backend::retire`), before hv-vp gives the frame back to the pool.
    let region = unsafe { VmcsRegion::new(&percpu::handle(), region, Tracked::assume_new()) };
    Block::new(
        &parts.caps,
        copy_host(&parts.host),
        region,
        &parts.filter,
        true,
    )
}

/// VMX's `Backend::forced`.
pub(crate) fn vmx_forced(parts: &Children) -> Intercepts {
    parts.forced
}

/// VMX's `Backend::exits`: the policy that the children's bitmaps were filled from.
pub(crate) fn vmx_exits(parts: &Children) -> ChildFilter {
    parts.exits
}

/// VMX's `Backend::native`: what the CPUs that run guests let a guest run natively, or nothing
/// where none does.
pub(crate) fn vmx_native() -> Native {
    vmx::shared().map_or(NO_NATIVE, |caps| caps.native)
}

/// What DispatchVp needs to switch the XSAVE state: the components that the CPUs support in XCR0
/// (CPUID.(EAX=0DH,ECX=0):EDX:EAX), each CPU's area for the root's state, `size` bytes from
/// `areas` on, by CPU index, and the bootstrap processor's enumeration of the state that hv
/// switches, from which hv takes both for every CPU (`xsave_same`).
pub struct Xsave {
    pub host: u64,
    pub areas: u64,
    pub size: u64,
    pub id: XsaveId,
}

/// What a CPU's CPUID says of the state that hv switches in software for children beside the
/// general registers: whether it has IA32_TSC_AUX (`has_tsc_aux`), PKU (CPUID.(EAX=07H,ECX=0):
/// ECX[3]), XSAVE's leaf 0DH's subleaf 0 but EBX, which follows XCR0, subleaf 1's EAX, and each
/// component's size, offset in the standard format, and alignment (subleaves 2 to 62: EAX, EBX,
/// and ECX).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct XsaveId {
    tsc_aux: bool,
    pku: bool,
    leaf: [u32; 4],
    components: [[u32; 3]; 61],
}

/// The calling CPU's enumeration of the state that hv switches (`XsaveId`).
fn xsave_id() -> XsaveId {
    const PKU: u32 = 1 << 3;
    let d0 = cpuid(0xd, 0);
    let mut components = [[0; 3]; 61];
    for (i, c) in (2..63u32).zip(components.iter_mut()) {
        let sub = cpuid(0xd, i);
        *c = [sub.eax, sub.ebx, sub.ecx];
    }
    XsaveId {
        tsc_aux: has_tsc_aux(),
        pku: cpuid(0, 0).eax >= 7 && cpuid(7, 0).ecx & PKU != 0,
        leaf: [d0.eax, d0.ecx, d0.edx, cpuid(0xd, 1).eax],
        components,
    }
}

/// Whether the calling CPU has IA32_TSC_AUX, one of the MSRs that hv switches for children
/// (`hv_vp::switch::SWITCHED_MSRS`): the CPUs that have RDTSCP (CPUID.80000001H:EDX[27]) or RDPID
/// (CPUID.(EAX=07H,ECX=0):ECX[22]) have it.
fn has_tsc_aux() -> bool {
    const RDTSCP: u32 = 1 << 27;
    const RDPID: u32 = 1 << 22;
    let extended = cpuid(0x8000_0000, 0).eax >= 0x8000_0001;
    (extended && cpuid(0x8000_0001, 0).edx & RDTSCP != 0)
        || (cpuid(0, 0).eax >= 7 && cpuid(7, 0).ecx & RDPID != 0)
}

/// Whether the calling CPU, of index `index`, enumerates the state that hv switches as the
/// bootstrap processor does (`Xsave::id`), from which hv takes the components that it switches and
/// the size of every CPU's area for the root's state: elsewhere XSAVEC could write past that area,
/// a child read the root's PKRU, or hv's switch of IA32_TSC_AUX fault. Each CPU finds out at its
/// first dispatch, and keeps the answer.
pub fn xsave_same(xsave: &Xsave, index: usize) -> bool {
    static SAME: [AtomicU8; percpu::MAX_CPUS] = [const { AtomicU8::new(0) }; percpu::MAX_CPUS];
    let Some(same) = SAME.get(index) else {
        return false;
    };
    match same.load(Ordering::Relaxed) {
        1 => true,
        2 => false,
        _ => {
            let ok = xsave_id() == xsave.id;
            if !ok {
                error!("world: CPU {index} runs no children: its XSAVE isn't the boot CPU's");
            }
            same.store(if ok { 1 } else { 2 }, Ordering::Relaxed);
            ok
        }
    }
}

/// The XSAVE areas and the host's CPUID results for the children's CPUID support, with the
/// backend's directory and children's shared parts (`World`): built once (`claimed`), the results
/// `recorded` first, then `published`.
struct Global {
    claimed: AtomicBool,
    recorded: AtomicBool,
    published: AtomicBool,
    capacity: AtomicU64,
    cpuid: UnsafeCell<[[u32; 4]; HOST_LEAVES.len()]>,
    xsave: UnsafeCell<Option<Xsave>>,
}

/// Backend `K`'s statics for children: the directory of their VPs and what their control blocks
/// share, which `start` writes with `Global`'s parts, under the same rules.
pub struct World<K: Backend> {
    directory: UnsafeCell<Option<Vps<K>>>,
    children: UnsafeCell<Option<K::Children>>,
}

impl<K: Backend> World<K> {
    /// The statics before `start`: no directory and no shared parts.
    pub const fn new() -> Self {
        Self {
            directory: UnsafeCell::new(None),
            children: UnsafeCell::new(None),
        }
    }
}

// SAFETY: only the call to `start` that claims the directory (`Global::claimed`) writes the
// directory and the children's parts, before it publishes them (`Global::published`), and
// `directory` and `children` read them only once they're published, after which they never change.
// The directory's slots are atomics, and the children's parts are `Sync` (`Backend::Children`).
unsafe impl<K: Backend> Sync for World<K> {}

/// VMX's statics for children (`Vmx::world`).
pub(crate) static VMX_WORLD: World<Vmx> = World::new();

/// SVM's statics for children (`Svm::world`), with what SVM's children's blocks share
/// (`world::svm`).
pub(crate) static SVM_WORLD: World<Svm> = World::new();

// SAFETY: only the call to `start` that claims the directory writes the XSAVE areas' place and the
// CPUID results, before it records and publishes them, and `xsave` and `Blocks::cpuid` read them
// only once they're recorded or published, after which they never change. Each CPU uses only its
// own XSAVE area.
unsafe impl Sync for Global {}

static GLOBAL: Global = Global {
    claimed: AtomicBool::new(false),
    recorded: AtomicBool::new(false),
    published: AtomicBool::new(false),
    capacity: AtomicU64::new(0),
    cpuid: UnsafeCell::new([[0; 4]; HOST_LEAVES.len()]),
    xsave: UnsafeCell::new(None),
};

/// Builds the directory of the children's VPs, with backend `K`'s blocks, for the partition
/// identifiers below `n`, whose VPs run on hv's CPUs, which take the values of the MSRs that hv
/// switches by `msr_rules`, and returns it with the number of identifiers that it has; where the
/// backend runs children, also what their control blocks share, and with XSAVEC and XSAVES, each
/// CPU's area for the root's XSAVE state. Where children can't run on the platform, since the
/// backend's `children` or `xsave_areas` refuses them and logs why, so that `xsave` is None, the
/// directory has the root's identifier alone, which the partition table then holds, so
/// CreatePartition fails with NO_RESOURCES and discovery reports a cap of 1. The bootstrap
/// processor calls it once, at boot, once the CPUs share their capabilities (`vmx::share`) and
/// before the partition table starts. A second call, a bound beyond the directory's, or a boot pool
/// without room for the areas stops hv.
pub fn start<K: Backend>(n: u64) -> (&'static Vps<K>, u64) {
    let cpus = percpu::cpus().len() as u64;
    if n > MAX_PARTITIONS || cpus > MAX_CPUS {
        stop::fatal(|| error!("world: no VP directory for {n} partitions and {cpus} CPUs"));
    }
    if GLOBAL.claimed.swap(true, Ordering::AcqRel) {
        stop::fatal(|| error!("world: the VP directory starts twice"));
    }
    let native = K::native();
    // SAFETY: only the call that claimed the directory writes the CPUID results, before it records
    // them, and nothing writes them afterwards.
    unsafe { *GLOBAL.cpuid.get() = host_cpuid(native) };
    GLOBAL.recorded.store(true, Ordering::Release);
    let children = K::children(&ChildFilter {
        spec_ctrl: mitigation::switches_spec_ctrl(),
    });
    let xsave = children.as_ref().and_then(|_| xsave_areas(cpus));
    let n = if xsave.is_some() { n } else { 1 };
    let world = K::world();
    // SAFETY: only the call that claimed the directory writes it, the children's parts, and the
    // XSAVE areas' place, before it publishes them, and nothing writes them afterwards.
    let vps: &'static Vps<K> = unsafe {
        *world.children.get() = children;
        *GLOBAL.xsave.get() = xsave;
        (*world.directory.get()).insert(Directory::new(n, cpus, msr_rules::<K>(), K::OWN_VP_TAGS))
    };
    GLOBAL.capacity.store(n, Ordering::Relaxed);
    GLOBAL.published.store(true, Ordering::Release);
    (vps, n)
}

/// Whether the CPU, whose paging features hv's CPUs share, has 5-level paging
/// (CPUID.(EAX=07H,ECX=0):ECX[16]); WRMSR then takes 57-bit canonical addresses, whatever CR4.LA57
/// says.
fn five_level() -> bool {
    const LA57: u32 = 1 << 16;
    cpuid(0, 0).eax >= 7 && cpuid(7, 0).ecx & LA57 != 0
}

/// Each of the `cpus` CPUs' area for the root's XSAVE state while a child runs, from the boot pool,
/// if the CPU has XSAVEC, which the children's compacted areas need, and XSAVES, without which it
/// has no IA32_XSS for hv to switch (`hv_vp::switch::SWITCHED_MSRS`), if XSAVE manages x87 and SSE,
/// which every VP's components include, if it has IA32_TSC_AUX, which hv switches too, if XSAVE
/// manages PKRU wherever the CPU has protection keys, since hv switches PKRU only through XSAVE and
/// a child may set CR4.PKE, and if the components that a child may enable fit a child's area, a
/// pool frame, in that format. Each area holds every component that the CPU supports in XCR0, in
/// the standard format (CPUID.(EAX=0DH,ECX=0):ECX) and in the compacted one, so XSAVEC never
/// writes past it, whichever of them hv saves. The areas start zeroed: XSAVEC writes none of the
/// XSAVE header's reserved bytes, which XRSTOR requires to be zero. Stops hv if the boot pool
/// can't spare them.
fn xsave_areas(cpus: u64) -> Option<Xsave> {
    const XSAVE: u32 = 1 << 26;
    const XSAVEC: u32 = 1 << 1;
    const XSAVES: u32 = 1 << 3;
    const PKU: u32 = 1 << 3;
    const PKRU: u64 = 1 << 9;
    let needed = XSAVEC | XSAVES;
    if cpuid(1, 0).ecx & XSAVE == 0 || cpuid(0xd, 1).eax & needed != needed {
        error!("world: children can't run: the CPU lacks XSAVEC or XSAVES");
        return None;
    }
    if !has_tsc_aux() {
        error!("world: children can't run: the CPU has no IA32_TSC_AUX, which hv switches");
        return None;
    }
    let leaf = cpuid(0xd, 0);
    let host = (u64::from(leaf.edx) << 32) | u64::from(leaf.eax);
    // Every VP's components include x87's and SSE's (hv-vp's `features_hosted`), which the switch
    // saves and loads.
    if host & 3 != 3 {
        error!("world: children can't run: XSAVE doesn't manage x87 and SSE state");
        return None;
    }
    // Without XSAVE's PKRU component, the root's PKRU would stay in the CPU for a child that sets
    // CR4.PKE.
    if cpuid(0, 0).eax >= 7 && cpuid(7, 0).ecx & PKU != 0 && host & PKRU == 0 {
        error!("world: children can't run: the CPU has PKU, but XSAVE doesn't manage PKRU");
        return None;
    }
    if compacted(host & CHILD_XSTATE) > PAGE_BYTES as u64 {
        error!("world: children can't run: their XSAVE components don't fit a frame");
        return None;
    }
    let size = u64::from(leaf.ecx).max(compacted(host)).div_ceil(4096) * 4096;
    let Some(areas) = memory::alloc_frames(size / 4096 * cpus) else {
        stop::fatal(|| error!("world: the boot pool has no room for {cpus} XSAVE areas"));
    };
    // SAFETY: the boot pool just gave hv these frames for good, and hv reaches them through
    // `virt`; nothing else uses them yet.
    unsafe { ptr::write_bytes(memory::virt(areas), 0, (size * cpus) as usize) };
    Some(Xsave {
        host,
        areas,
        size,
        id: xsave_id(),
    })
}

/// The bytes that XSAVEC writes for `components` (SDM Vol. 1 §13.4.3): the legacy area and the
/// XSAVE header, then each component from 2 on, with CPUID.(EAX=0DH,ECX=i):EAX bytes, at an offset
/// aligned to 64 bytes where CPUID.(EAX=0DH,ECX=i):ECX[1] says so.
fn compacted(components: u64) -> u64 {
    (2..63u32)
        .filter(|&i| components & (1 << i) != 0)
        .fold(576, |end, i| {
            let c = cpuid(0xd, i);
            let start = if c.ecx & 2 != 0 {
                end.next_multiple_of(64)
            } else {
                end
            };
            start + u64::from(c.eax)
        })
}

/// The highest XSAVE component, whose subleaf of leaf 0Dh is the last that `HOST_LEAVES` holds
/// (hv-spec's `xsave::MAX_COMPONENT`): bit 63 of XCR0 and IA32_XSS is reserved.
const MAX_COMPONENT: u32 = 62;

/// The CPUID leaves and subleaves whose results the children's CPUID support and TranslateGva's
/// walk start from (hv-spec's `host_cpuid`): leaf 0, whose vendor tells AMD's paging from Intel's,
/// leaf 1, leaf 7's subleaves 0 to 2, leaf 0Dh's subleaves 0 to `MAX_COMPONENT`, so that every
/// component's subleaf is the CPU's layout (hv-spec's `xsave::layout`), and leaves 8000_0001h,
/// 8000_0007h, and 8000_0008h. Leaves 0, 1, and 8000_000xh take no subleaf.
const HOST_LEAVES: [(u32, u32); MAX_COMPONENT as usize + 9] = {
    let mut leaves = [(0, 0); MAX_COMPONENT as usize + 9];
    leaves[0] = (0, 0);
    leaves[1] = (1, 0);
    leaves[2] = (7, 0);
    leaves[3] = (7, 1);
    leaves[4] = (7, 2);
    let mut component = 0;
    while component <= MAX_COMPONENT {
        leaves[5 + component as usize] = (0xd, component);
        component += 1;
    }
    let n = leaves.len();
    leaves[n - 3] = (0x8000_0001, 0);
    leaves[n - 2] = (0x8000_0007, 0);
    leaves[n - 1] = (0x8000_0008, 0);
    leaves
};

/// No instruction that a guest executes natively: where no CPU runs guests.
pub(crate) const NO_NATIVE: Native = Native {
    rdtscp: false,
    invpcid: false,
    xsaves: false,
    user_wait: false,
};

/// The bootstrap processor's CPUID results for `HOST_LEAVES`, where hv's CPUs run a child's
/// instructions natively as `native` says: what the CPUs agree on, their features and XSAVE layout
/// (hv-spec's `host_cpuid`). The fields that identify a CPU or its topology, leaf 1's EAX and EBX
/// and 8000_0008h's ECX, are zeros, as is 0Dh's EBX in subleaves 0 and 1, which follows XCR0 and
/// IA32_XSS. RDTSCP and RDPID, INVPCID, and XSAVES and XRSTORS are clear where a child can't run
/// them natively, and XSAVES and XRSTORS also where a CPU may lose the XMM registers in XSAVES
/// (AMD's erratum 1386, `mitigation::xsaves_broken`). RDSEED is clear where a CPU may report
/// success for a number that isn't random (`mitigation::rdseed_broken`). Leaf 7's IBRS_IBPB and
/// 8000_0008h's IBPB are clear where a CPU lacks the IBPB that hv takes
/// (`mitigation::ibpb_missing`), since hv then refuses a child's IBPB (hv-vp's
/// `exits::ibpb_announced`). A leaf beyond the CPU's last is zeros, since CPUID would answer it
/// with the last one's results.
fn host_cpuid(native: Native) -> [[u32; 4]; HOST_LEAVES.len()] {
    const INVPCID: u32 = 1 << 10;
    const RDSEED: u32 = 1 << 18;
    const RDPID: u32 = 1 << 22;
    const XSAVES: u32 = 1 << 3;
    const RDTSCP: u32 = 1 << 27;
    const IBRS_IBPB: u32 = 1 << 26;
    const IBPB: u32 = 1 << 12;
    let last = cpuid(0, 0).eax;
    let last_extended = cpuid(0x8000_0000, 0).eax;
    let mut results = HOST_LEAVES.map(|(leaf, subleaf)| {
        let beyond = if leaf >= 0x8000_0000 {
            leaf > last_extended
        } else {
            leaf > last
        };
        if beyond {
            [0; 4]
        } else {
            let r = cpuid(leaf, subleaf);
            [r.eax, r.ebx, r.ecx, r.edx]
        }
    });
    // Leaves 1, 7.0, 0Dh.0, 0Dh.1, 8000_0001h, and 8000_0008h.
    let [_, one, seven, _, _, d0, d1, .., ext1, _, ext8] = &mut results;
    one[0] = 0;
    one[1] = 0;
    d0[1] = 0;
    d1[1] = 0;
    ext8[2] = 0;
    if !native.rdtscp {
        seven[2] &= !RDPID;
        ext1[3] &= !RDTSCP;
    }
    if !native.invpcid {
        seven[1] &= !INVPCID;
    }
    if !native.xsaves || mitigation::xsaves_broken() {
        d1[0] &= !XSAVES;
    }
    if mitigation::rdseed_broken() {
        seven[1] &= !RDSEED;
    }
    if mitigation::ibpb_missing() {
        seven[3] &= !IBRS_IBPB;
        ext8[1] &= !IBPB;
    }
    results
}

/// VMX's `Backend::children`: what the children's control blocks share, with the children's
/// filter `children`, from the bootstrap processor, which runs this, if it and the other CPUs run
/// guests, allow the exits that a child needs beside the ones that they force
/// (`hv_vp::vps::Blocks::forced`), and have every VP tag that a child's VP takes (`LAST_VP_TAG`).
pub(crate) fn vmx_children(children: &ChildFilter) -> Option<Children> {
    let offer = vmx::shared()?;
    let forced = offer.forced;
    let child = Intercepts {
        nmi: true,
        ..forced
    }
    .for_child();
    if !offer.allows(child) {
        error!("world: children can't run: the CPUs don't allow the exits that a child needs");
        return None;
    }
    if LAST_VP_TAG > offer.max_vp_tag {
        error!("world: children can't run: the CPUs don't have the children's VP tags");
        return None;
    }
    let Ok(caps) = discover(&read_raw()) else {
        error!(
            "world: children can't run: the bootstrap processor's VMX capabilities don't decode"
        );
        return None;
    };
    // SAFETY: the bootstrap processor runs this before it runs the root, so it holds no mutable
    // reference to its VMX state.
    let Some(vmx) = (unsafe { percpu::current().vmx() }) else {
        error!("world: children can't run: the bootstrap processor has no VMX state");
        return None;
    };
    let host = copy_host(&vmx.host().0);
    let bitmaps = &raw mut BITMAPS;
    // SAFETY: only the call that claimed the directory fills the bitmaps, before any child exists,
    // and they never change afterwards; they're in hv's image, at this address. The children's
    // filter makes every MSR access exit but those that a child reaches natively, which writes of
    // the x2APIC ICR aren't (`ChildFilter`), so the MSR bitmap makes them exit, as `Filter::new`
    // requires.
    let filter = unsafe {
        (*bitmaps).fill(children);
        Filter::new(&*bitmaps, vmx::physical(bitmaps as u64))
    };
    Some(Children {
        caps,
        host,
        filter,
        exits: *children,
        forced,
    })
}

/// The directory of the children's VPs, with backend `K`'s blocks, once it has started.
pub fn directory<K: Backend>() -> Option<&'static Vps<K>> {
    if GLOBAL.published.load(Ordering::Acquire) {
        // SAFETY: the directory never changes once published.
        unsafe { (*K::world().directory.get()).as_ref() }
    } else {
        None
    }
}

/// The number of partition identifiers that the directory has, once it has started, else 0.
fn capacity() -> u64 {
    if GLOBAL.published.load(Ordering::Acquire) {
        GLOBAL.capacity.load(Ordering::Relaxed)
    } else {
        0
    }
}

/// The rules by which hv's CPUs take the values of the MSRs that hv switches for children under
/// backend `K` (`hv_vp::exits::msrs_loadable`): whether they have 5-level paging, which they share,
/// and whether they reserve STAR's bits 31:0 (`Backend::STAR_LOW_RESERVED`): Intel's do, under VMX,
/// and AMD's don't, under SVM. `start` gives them to the VP directory, by whose rules DispatchVp
/// checks the VPs (`Directory::msr_rules`).
pub(crate) fn msr_rules<K: Backend>() -> MsrRules {
    MsrRules {
        la57: five_level(),
        star_low_reserved: K::STAR_LOW_RESERVED,
    }
}

/// What DispatchVp needs to switch the XSAVE state, once the directory has started, if children
/// can run.
fn xsave() -> Option<&'static Xsave> {
    if GLOBAL.published.load(Ordering::Acquire) {
        // SAFETY: the areas' place never changes once published.
        unsafe { (*GLOBAL.xsave.get()).as_ref() }
    } else {
        None
    }
}

/// What the children's control blocks share with backend `K`, once the directory has started, if
/// hv runs guests.
fn children<K: Backend>() -> Option<&'static K::Children> {
    if GLOBAL.published.load(Ordering::Acquire) {
        // SAFETY: the parts never change once published.
        unsafe { (*K::world().children.get()).as_ref() }
    } else {
        None
    }
}
