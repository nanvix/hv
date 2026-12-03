// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The world switch's glue (docs/architecture/partitions-and-world-switch.md): the directory of the
//! children's VPs, which the partition table's VP calls and DispatchVp share, where hv reaches the
//! frames of its pool that hold the VPs' records and the areas that the records name, the parts of
//! a new child VP that only hv's backend knows: its control block, with the children's shared
//! intercept filter, and DispatchVp itself (`dispatch`).
//!
//! hv builds the directory once at boot, before the partition table starts, and keeps it for good
//! (`start`): a call reads it without the table's lock, and its slots outlive the VPs. With it, hv
//! takes each CPU's area for the root's XSAVE state while a child runs.

mod dispatch;

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use hv_hwspec::vmx::host::VmcsHost;
use hv_hypercall::page::Page;
use hv_intrinsics::cpu::{cpuid, read_tsc};
use hv_paging::hv::DIRECT_BASE;
use hv_paging::mem::DirectRam;
use hv_virt::caps::Intercepts;
use hv_vmx::block::Block;
use hv_vmx::caps::{Caps, discover};
use hv_vmx::cpu::{Region, copy_host, read_raw};
use hv_vmx::filter::{Bitmaps, Filter};
use hv_vp::directory::slot::MAX_CPUS;
use hv_vp::directory::{Directory, MAX_PARTITIONS, Records};
use hv_vp::record::Record;
use hv_vp::switch::{CHILD_XSTATE, ChildFilter};
use hv_vp::vps::Blocks;
use vstd::prelude::Tracked;
use vstd::raw_ptr::PointsTo;

pub use self::dispatch::dispatch_vp;
use crate::log::error;
use crate::{memory, percpu, stop, vmx};

/// The directory of the children's VPs.
pub type Vps = Directory<Record<Block>, Frames>;

/// Where hv reaches the frames of its pool: through its direct map, at their physical addresses.
pub struct Frames;

impl Records<Record<Block>> for Frames {
    fn exec_page<T>(frame: u64) -> *mut T {
        memory::virt(frame).cast()
    }

    unsafe fn take<T>(_: u64) -> Tracked<PointsTo<T>> {
        Tracked::assume_new()
    }
}

impl Blocks<Block> for Frames {
    unsafe fn fresh(region: u64) -> Block {
        let Some(parts) = children() else {
            stop::fatal(|| error!("world: a child's VP without VMX"));
        };
        let vmcs = memory::virt(region).cast::<Region>();
        // SAFETY: the caller took the frame from hv's pool for the block, so nothing else uses it,
        // and hv's direct map reaches it.
        unsafe {
            vmcs.write(Region([0; 1024]));
            (*vmcs).0[0] = parts.caps.revision();
        }
        // SAFETY: the region starts with the revision identifier, and no other block uses it.
        unsafe {
            Block::new(
                &parts.caps,
                copy_host(&parts.host),
                region,
                &parts.filter,
                true,
            )
        }
    }

    fn forced() -> Intercepts {
        match children() {
            Some(parts) => parts.forced,
            None => stop::fatal(|| error!("world: a child's VP without VMX")),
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

    fn cpuid(leaf: u32, subleaf: u32) -> [u32; 4] {
        let r = hv_intrinsics::cpu::cpuid(leaf, subleaf);
        [r.eax, r.ebx, r.ecx, r.edx]
    }

    fn tsc() -> u64 {
        read_tsc()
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

/// What every child VP's control block shares: the VMX capabilities of the bootstrap processor,
/// its host state, which every entry overwrites with the entering processor's, the children's
/// intercept filter, and the exits that every CPU forces.
struct Children {
    caps: Caps,
    host: VmcsHost,
    filter: Filter,
    forced: Intercepts,
}

/// The children's I/O and MSR bitmaps (`hv_vp::switch::ChildFilter`).
static mut BITMAPS: Bitmaps = Bitmaps {
    io: [0; 1024],
    msr: [0; 512],
};

/// What DispatchVp needs to switch the XSAVE state: the components that the CPUs support in XCR0
/// (CPUID.(EAX=0DH,ECX=0):EDX:EAX), and each CPU's area for the root's state, `size` bytes from
/// `areas` on, by CPU index.
pub struct Xsave {
    pub host: u64,
    pub areas: u64,
    pub size: u64,
}

/// The directory, the children's shared parts, the XSAVE areas, and whether the CPUs have 5-level
/// paging: built once (`claimed`), then `published`.
struct Global {
    claimed: AtomicBool,
    published: AtomicBool,
    capacity: AtomicU64,
    la57: AtomicBool,
    directory: UnsafeCell<Option<Vps>>,
    children: UnsafeCell<Option<Children>>,
    xsave: UnsafeCell<Option<Xsave>>,
}

// SAFETY: only the call to `start` that claims the directory writes it, the children's parts, and
// the XSAVE areas' place, before it publishes them, and `directory`, `children`, and `xsave` read
// them only once they're published, after which they never change. The directory's slots are
// atomics, and each CPU uses only its own XSAVE area.
unsafe impl Sync for Global {}

static GLOBAL: Global = Global {
    claimed: AtomicBool::new(false),
    published: AtomicBool::new(false),
    capacity: AtomicU64::new(0),
    la57: AtomicBool::new(false),
    directory: UnsafeCell::new(None),
    children: UnsafeCell::new(None),
    xsave: UnsafeCell::new(None),
};

/// Builds the directory of the children's VPs, for the partition identifiers below `n`, whose VPs
/// run on hv's CPUs, and returns it; with VMX, also what their control blocks share, and with
/// XSAVEC, each CPU's area for the root's XSAVE state. The bootstrap processor calls it once, at
/// boot, once the CPUs share their capabilities (`vmx::share`) and before the partition table
/// starts. A second call, a bound beyond the directory's, or a boot pool without room for the
/// areas stops hv.
pub fn start(n: u64) -> &'static Vps {
    let cpus = percpu::cpus().len() as u64;
    if n > MAX_PARTITIONS || cpus > MAX_CPUS {
        stop::fatal(|| error!("world: no VP directory for {n} partitions and {cpus} CPUs"));
    }
    if GLOBAL.claimed.swap(true, Ordering::AcqRel) {
        stop::fatal(|| error!("world: the VP directory starts twice"));
    }
    let children = shared();
    let xsave = children.as_ref().and_then(|_| xsave_areas(cpus));
    // SAFETY: only the call that claimed the directory writes it, the children's parts, and the
    // XSAVE areas' place, before it publishes them, and nothing writes them afterwards.
    let vps: &'static Vps = unsafe {
        *GLOBAL.children.get() = children;
        *GLOBAL.xsave.get() = xsave;
        (*GLOBAL.directory.get()).insert(Directory::new(n, cpus))
    };
    GLOBAL.capacity.store(n, Ordering::Relaxed);
    GLOBAL.la57.store(five_level(), Ordering::Relaxed);
    GLOBAL.published.store(true, Ordering::Release);
    vps
}

/// Whether the CPU, whose paging features hv's CPUs share, has 5-level paging
/// (CPUID.(EAX=07H,ECX=0):ECX[16]); WRMSR then takes 57-bit canonical addresses, whatever CR4.LA57
/// says.
fn five_level() -> bool {
    const LA57: u32 = 1 << 16;
    cpuid(0, 0).eax >= 7 && cpuid(7, 0).ecx & LA57 != 0
}

/// Each of the `cpus` CPUs' area for the root's XSAVE state while a child runs, from the boot pool,
/// if the CPU has XSAVEC, which the children's compacted areas need, and the components that a
/// child may enable fit a child's area, a pool frame, in that format. Each area holds every
/// component that the CPU supports in XCR0, in the standard format (CPUID.(EAX=0DH,ECX=0):ECX) and
/// in the compacted one, so XSAVEC never writes past it, whichever of them hv saves. Stops hv if
/// the boot pool can't spare them.
fn xsave_areas(cpus: u64) -> Option<Xsave> {
    const XSAVE: u32 = 1 << 26;
    const XSAVEC: u32 = 1 << 1;
    if cpuid(1, 0).ecx & XSAVE == 0 || cpuid(0xd, 1).eax & XSAVEC == 0 {
        error!("world: children can't run: the CPU lacks XSAVEC");
        return None;
    }
    let leaf = cpuid(0xd, 0);
    let host = (u64::from(leaf.edx) << 32) | u64::from(leaf.eax);
    if compacted(host & CHILD_XSTATE) > PAGE_BYTES as u64 {
        error!("world: children can't run: their XSAVE components don't fit a frame");
        return None;
    }
    let size = u64::from(leaf.ecx).max(compacted(host)).div_ceil(4096) * 4096;
    let Some(areas) = memory::alloc_frames(size / 4096 * cpus) else {
        stop::fatal(|| error!("world: the boot pool has no room for {cpus} XSAVE areas"));
    };
    Some(Xsave { host, areas, size })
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

/// What the children's control blocks share, from the bootstrap processor, which runs this, if it
/// and the other CPUs run guests and allow the exits that a child needs beside the ones that they
/// force (`hv_vp::vps::Blocks::forced`).
fn shared() -> Option<Children> {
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
    let caps = discover(&read_raw()).ok()?;
    // SAFETY: the bootstrap processor runs this before it runs the root, so it holds no mutable
    // reference to its VMX state.
    let host = copy_host(&unsafe { percpu::current().vmx() }?.host().0);
    let bitmaps = &raw mut BITMAPS;
    // SAFETY: only the call that claimed the directory fills the bitmaps, before any child exists,
    // and they never change afterwards; they're in hv's image, at this address.
    let filter = unsafe {
        (*bitmaps).fill(&ChildFilter);
        Filter::new(&*bitmaps, vmx::physical(bitmaps as u64))
    };
    Some(Children {
        caps,
        host,
        filter,
        forced,
    })
}

/// The directory of the children's VPs, once it has started.
pub fn directory() -> Option<&'static Vps> {
    if GLOBAL.published.load(Ordering::Acquire) {
        // SAFETY: the directory never changes once published.
        unsafe { (*GLOBAL.directory.get()).as_ref() }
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

/// Whether hv's CPUs have 5-level paging, once the directory has started, else false.
fn la57() -> bool {
    GLOBAL.published.load(Ordering::Acquire) && GLOBAL.la57.load(Ordering::Relaxed)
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

/// What the children's control blocks share, once the directory has started, if hv runs guests.
fn children() -> Option<&'static Children> {
    if GLOBAL.published.load(Ordering::Acquire) {
        // SAFETY: the parts never change once published.
        unsafe { (*GLOBAL.children.get()).as_ref() }
    } else {
        None
    }
}
