// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The world switch's glue (docs/architecture/partitions-and-world-switch.md): so far, the
//! directory of the children's VPs, which the partition table's VP calls and DispatchVp share,
//! and where hv reaches the frames of its pool that hold the VPs' records and the areas that the
//! records name.
//!
//! hv builds the directory once at boot, before the partition table starts, and keeps it for good
//! (`start`): a call reads it without the table's lock, and its slots outlive the VPs.

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, Ordering};

use hv_vmx::block::Block;
use hv_vp::directory::slot::MAX_CPUS;
use hv_vp::directory::{Directory, MAX_PARTITIONS, Records};
use hv_vp::record::Record;
use vstd::prelude::Tracked;
use vstd::raw_ptr::PointsTo;

use crate::log::error;
use crate::{memory, percpu, stop};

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

/// The directory: built once (`claimed`), then `published`.
struct Global {
    claimed: AtomicBool,
    published: AtomicBool,
    directory: UnsafeCell<Option<Vps>>,
}

// SAFETY: only the call to `start` that claims the directory writes it, before it publishes it,
// and `directory` reads it only once it's published, after which it never changes. Its slots are
// atomics.
unsafe impl Sync for Global {}

static GLOBAL: Global = Global {
    claimed: AtomicBool::new(false),
    published: AtomicBool::new(false),
    directory: UnsafeCell::new(None),
};

/// Builds the directory of the children's VPs, for the partition identifiers below `n`, whose VPs
/// run on hv's CPUs, and returns it. The partition table's hookup calls it once, at boot, before
/// the table starts. A second call, or a bound beyond the directory's, stops hv.
#[allow(dead_code, reason = "the partition table's hookup calls it")]
pub fn start(n: u64) -> &'static Vps {
    let cpus = percpu::cpus().len() as u64;
    if n > MAX_PARTITIONS || cpus > MAX_CPUS {
        stop::fatal(|| error!("world: no VP directory for {n} partitions and {cpus} CPUs"));
    }
    if GLOBAL.claimed.swap(true, Ordering::AcqRel) {
        stop::fatal(|| error!("world: the VP directory starts twice"));
    }
    // SAFETY: only the call that claimed the directory writes it, before it publishes it, and
    // nothing writes it afterwards.
    let vps: &'static Vps = unsafe { (*GLOBAL.directory.get()).insert(Directory::new(n, cpus)) };
    GLOBAL.published.store(true, Ordering::Release);
    vps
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
