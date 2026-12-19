// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The ports of the partition table that the targets run: every double is hv-partition's own
//! ([`crate::doubles`]), which its host tests use, so a change to a port that updates them keeps
//! the targets building, with one double per port. The root's identity maps, in its EPT and in its
//! IOMMU domain, keep their failures in [`Switch`]es and what they hid in [`Hidden`] sets, of which
//! a run keeps clones: it turns the failures on and off, as a page-table split that finds no table
//! and an IOTLB drain that times out do, and new MTRR values cut large pages, and it reads what the
//! maps hid while the partition table owns them. Every double asserts the preconditions that its
//! port's specification gives the verified code, so a call outside them stops the run as a crash.

use std::alloc::{Layout, alloc_zeroed, dealloc};

use hv_paging::mem::DirectMem;

pub use crate::doubles::ports::{Cpus, Domain, Hidden, Reach, RootMap, Space, Switch};
pub use crate::doubles::vps::Directory;

/// Memory that a pool zeroes the frames that it frees or hands back through: a buffer that holds
/// the frames below an end, at their address plus its base. It's freed when dropped, after the
/// partition table that uses it.
pub struct Ram {
    base: *mut u8,
    layout: Layout,
}

impl Ram {
    /// A zeroed buffer for the frames below `end`, which isn't 0.
    pub fn new(end: u64) -> Self {
        let bytes = end.checked_mul(0x1000);
        let size = bytes.and_then(|bytes| usize::try_from(bytes).ok());
        let size = size.expect("the frames fit in the address space");
        let layout = Layout::from_size_align(size, 0x1000).expect("the layout is valid");
        assert!(size != 0);
        // SAFETY: the layout has a nonzero size.
        let base = unsafe { alloc_zeroed(layout) };
        assert!(!base.is_null());
        Ram { base, layout }
    }

    /// The memory through which a pool reaches the frames.
    ///
    /// # Safety
    ///
    /// The pool adopts only frames below the end that [`Ram::new`] was given, and `self` outlives
    /// it.
    pub unsafe fn memory(&self) -> DirectMem {
        // SAFETY: the buffer holds the frames at their address plus its base, as the caller
        // guarantees that the pool needs, and nothing else uses them.
        unsafe { DirectMem::new(self.base as u64) }
    }
}

impl Drop for Ram {
    fn drop(&mut self) {
        // SAFETY: `new` allocated the buffer with this layout.
        unsafe { dealloc(self.base, self.layout) };
    }
}
