// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The world switch's glue (docs/architecture/partitions-and-world-switch.md): so far, the
//! directory of the children's VPs, which the partition table's VP calls and DispatchVp share,
//! where hv reaches the frames of its pool that hold the VPs' records and the areas that the
//! records name, and the parts of a new child VP that only hv's backend knows: its control block,
//! with the children's shared intercept filter.
//!
//! hv builds the directory once at boot, before the partition table starts, and keeps it for good
//! (`start`): a call reads it without the table's lock, and its slots outlive the VPs.

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, Ordering};

use hv_hwspec::vmx::host::VmcsHost;
use hv_hypercall::page::Page;
use hv_intrinsics::cpu::read_tsc;
use hv_partition::root::cr::{CR0_NE, CR4_SMXE, CR4_VMXE, actual_cr0, actual_cr4};
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::guest::{CHILD_CR0, CHILD_CR4, Owned, Reg};
use hv_vmx::block::Block;
use hv_vmx::caps::{Caps, discover};
use hv_vmx::cpu::{Region, copy_host, read_raw};
use hv_vmx::filter::{Bitmaps, Filter};
use hv_vp::directory::slot::MAX_CPUS;
use hv_vp::directory::{Directory, MAX_PARTITIONS, Records};
use hv_vp::dispatch::CHILD_VPID;
use hv_vp::record::Record;
use hv_vp::switch::ChildFilter;
use hv_vp::vps::Blocks;
use vstd::prelude::Tracked;
use vstd::raw_ptr::PointsTo;

use crate::log::error;
use crate::{memory, percpu, stop, vmx};

/// The directory of the children's VPs.
pub type Vps = Directory<Record<Block>, Frames>;

/// CR0 as a VP reads it at reset: CD, NW, and ET (SDM Vol. 3A, Table 10-1).
const RESET_CR0: u64 = 0x6000_0010;

/// The bits of CR0 and CR4 that hv owns for children: the children's own (`CHILD_CR0`,
/// `CHILD_CR4`), and those that VMX operation fixes to 1 (CR0.NE, CR4.VMXE) or that SMX uses
/// (CR4.SMXE), which a child reads from its shadow.
const OWNED_CR0: u64 = CHILD_CR0 | CR0_NE;
const OWNED_CR4: u64 = CHILD_CR4 | CR4_VMXE | CR4_SMXE;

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
    unsafe fn block(region: u64, ept: u64) -> Block {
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
        let mut block = unsafe {
            Block::new(
                &parts.caps,
                copy_host(&parts.host),
                region,
                &parts.filter,
                true,
            )
        };
        block.set_translation(ept, CHILD_VPID);
        block.set_intercepts(
            Intercepts {
                nmi: true,
                ..parts.forced
            }
            .for_child(),
        );
        let cr0 = Owned {
            mask: OWNED_CR0,
            shadow: RESET_CR0 & OWNED_CR0,
        };
        let cr4 = Owned {
            mask: OWNED_CR4,
            shadow: 0,
        };
        block.set_cr_ownership(cr0, cr4);
        block.set_reg(Reg::Cr0, actual_cr0(RESET_CR0 & !CHILD_CR0));
        block.set_reg(Reg::Cr4, actual_cr4(0));
        block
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

/// The directory and the children's shared parts: built once (`claimed`), then `published`.
struct Global {
    claimed: AtomicBool,
    published: AtomicBool,
    directory: UnsafeCell<Option<Vps>>,
    children: UnsafeCell<Option<Children>>,
}

// SAFETY: only the call to `start` that claims the directory writes it and the children's parts,
// before it publishes them, and `directory` and `children` read them only once they're published,
// after which they never change. The directory's slots are atomics.
unsafe impl Sync for Global {}

static GLOBAL: Global = Global {
    claimed: AtomicBool::new(false),
    published: AtomicBool::new(false),
    directory: UnsafeCell::new(None),
    children: UnsafeCell::new(None),
};

/// Builds the directory of the children's VPs, for the partition identifiers below `n`, whose VPs
/// run on hv's CPUs, and returns it; with VMX, also what their control blocks share. The bootstrap
/// processor calls it once, at boot, once the CPUs share their capabilities (`vmx::share`) and
/// before the partition table starts. A second call, or a bound beyond the directory's, stops hv.
#[allow(dead_code, reason = "the partition table's hookup calls it")]
pub fn start(n: u64) -> &'static Vps {
    let cpus = percpu::cpus().len() as u64;
    if n > MAX_PARTITIONS || cpus > MAX_CPUS {
        stop::fatal(|| error!("world: no VP directory for {n} partitions and {cpus} CPUs"));
    }
    if GLOBAL.claimed.swap(true, Ordering::AcqRel) {
        stop::fatal(|| error!("world: the VP directory starts twice"));
    }
    // SAFETY: only the call that claimed the directory writes it and the children's parts, before
    // it publishes them, and nothing writes them afterwards.
    let vps: &'static Vps = unsafe {
        *GLOBAL.children.get() = shared();
        (*GLOBAL.directory.get()).insert(Directory::new(n, cpus))
    };
    GLOBAL.published.store(true, Ordering::Release);
    vps
}

/// What the children's control blocks share, from the bootstrap processor, which runs this, if it
/// and the other CPUs run guests.
fn shared() -> Option<Children> {
    let forced = vmx::shared()?.forced;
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
#[allow(dead_code, reason = "DispatchVp reads it")]
pub fn directory() -> Option<&'static Vps> {
    if GLOBAL.published.load(Ordering::Acquire) {
        // SAFETY: the directory never changes once published.
        unsafe { (*GLOBAL.directory.get()).as_ref() }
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
