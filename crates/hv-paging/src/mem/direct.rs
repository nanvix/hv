// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Tables in frames that hv reaches through a mapping of physical memory, and RAM that hv reads
//! through the same mapping.

use core::sync::atomic::{AtomicU64, Ordering};

use hv_hwspec::addr::PhysMem;
use vstd::prelude::*;

use super::{Load, TableMem};

verus! {

/// Tables in physical frames that hv reaches at their physical address plus a fixed offset: 0
/// under hvloader's identity map, or the base of hv's direct map. Trusted (docs/TRUSTED.md): it
/// reads and writes the frames through raw pointers, and assumes that they hold what its
/// contents say. Its history is ghost bookkeeping: each change records the new contents.
pub struct DirectMem {
    offset: u64,
    #[allow(dead_code)]
    contents: Ghost<Map<u64, Seq<u64>>>,
    #[allow(dead_code)]
    history: Ghost<Seq<Map<u64, Seq<u64>>>>,
}

/// Loads of entries through the mapping of a [`DirectMem`], from tables that other processors may
/// be changing: what a walk that takes no lock reads. Trusted (docs/TRUSTED.md).
#[derive(Clone, Copy)]
pub struct DirectLoad {
    offset: u64,
}

impl DirectMem {
    /// Memory that holds no table yet, and reaches frame `f` at `f + offset`.
    ///
    /// # Safety
    ///
    /// Each frame that the memory adopts must be RAM that hv uses for nothing else until the
    /// memory forgets it, mapped read-write at its address plus `offset` for as long as the memory
    /// holds it.
    #[verifier::external_body]
    pub unsafe fn new(offset: u64) -> (mem: Self)
        ensures
            mem.inv(),
            mem.contents() == Map::<u64, Seq<u64>>::empty(),
    {
        DirectMem { offset, contents: Ghost::assume_new(), history: Ghost::assume_new() }
    }

    /// Loads through the same mapping as the memory.
    ///
    /// # Safety
    ///
    /// Each frame that a load reaches must be RAM, mapped at its address plus the offset. A walk
    /// of a partition's EPT reaches only its tables, or tables that it unlinked meanwhile, which
    /// stay in the pool: hv must keep the pool from handing them out again before the walk ends.
    /// The CPU that walks does that by withholding its shootdown refresh, so that no call that
    /// unlinks a table can finish its wait, and release the lock, before the walk ends.
    #[verifier::external_body]
    pub unsafe fn loads(&self) -> DirectLoad {
        DirectLoad { offset: self.offset }
    }
}

impl Load for DirectLoad {
    #[verifier::external_body]
    fn load(&self, frame: u64, index: u64) -> (entry: u64) {
        let entry = frame.wrapping_add(self.offset).wrapping_add(index * 8) as *mut u64;
        // SAFETY: the frame is RAM mapped at `frame + offset` (`DirectMem::loads`), a page-aligned
        // address, and `index < 512` keeps the 8-byte-aligned entry in it. Every access to an entry
        // is atomic, so the load reads the entry whole while another processor stores it, and it
        // pairs with the stores' release ordering: a walk that reads a link to a table then reads
        // the entries stored before the link.
        let entry = unsafe { AtomicU64::from_ptr(entry) };
        entry.load(Ordering::Acquire)
    }
}

impl TableMem for DirectMem {
    closed spec fn contents(&self) -> Map<u64, Seq<u64>> {
        self.contents@
    }

    closed spec fn history(&self) -> Seq<Map<u64, Seq<u64>>> {
        self.history@
    }

    closed spec fn inv(&self) -> bool {
        true
    }

    #[verifier::external_body]
    fn read(&self, frame: u64, index: u64) -> (entry: u64) {
        let entry = frame.wrapping_add(self.offset).wrapping_add(index * 8) as *mut u64;
        // SAFETY: the memory holds `frame`, so it's mapped at `frame + offset` (`new`), a
        // page-aligned address, and `index < 512` keeps the 8-byte-aligned entry in it. Other
        // processors may load entries while hv stores them (`DirectLoad`), so every access to an
        // entry is atomic; hv's lock orders this load after hv's own stores.
        let entry = unsafe { AtomicU64::from_ptr(entry) };
        entry.load(Ordering::Relaxed)
    }

    #[verifier::external_body]
    fn write(&mut self, frame: u64, index: u64, entry: u64) {
        let slot = frame.wrapping_add(self.offset).wrapping_add(index * 8) as *mut u64;
        // SAFETY: as in `read`; the mapping is writable, and hv uses the frame for nothing else.
        // Hardware and other processors' loads walk the tables while hv changes them, so each
        // entry changes in one atomic store, whose release ordering publishes the entries stored
        // before it, such as those of a table before the link to it.
        let slot = unsafe { AtomicU64::from_ptr(slot) };
        slot.store(entry, Ordering::Release)
    }

    #[verifier::external_body]
    fn adopt(&mut self, _frame: u64) {
    }

    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    fn forget(&mut self, frame: u64) {
        self.contents = Ghost(self.contents@.remove(frame));
        self.history = Ghost(self.history@.push(self.contents@));
    }
}

/// RAM that hv reads at its physical address plus a fixed offset, the base of hv's direct map, one
/// 8-byte word at a time: what hv's reads of a child's memory load. Trusted (docs/TRUSTED.md): it
/// loads through raw pointers, and assumes that the loads of one value see one snapshot of RAM,
/// `words()`, although the child and other processors may write it meanwhile. hv makes a fresh
/// value for each call.
pub struct DirectRam {
    offset: u64,
    #[allow(dead_code)]
    words: Ghost<PhysMem>,
}

impl DirectRam {
    /// The 8-byte value at each 8-byte-aligned physical address, as the loads return it.
    pub closed spec fn words(&self) -> PhysMem {
        self.words@
    }

    /// RAM that hv reads at its physical address plus `offset`.
    ///
    /// # Safety
    ///
    /// `offset` must be a multiple of 8, as the base of hv's direct map is, so that the address of
    /// an 8-byte-aligned word stays aligned. Each word that a load reaches must be RAM, mapped at
    /// its address plus `offset`, for as long as the value lives. hv reads a child's memory only
    /// where the child's address space maps it, during a call that keeps those frames from going
    /// back to the root.
    #[verifier::external_body]
    pub unsafe fn new(offset: u64) -> Self {
        DirectRam { offset, words: Ghost::assume_new() }
    }

    /// Loads the 8 bytes at `addr`, an 8-byte-aligned physical address.
    #[verifier::external_body]
    pub fn load(&self, addr: u64) -> (value: u64)
        requires
            addr & 7 == 0,
            addr < 0x10_0000_0000_0000,
        ensures
            value == self.words()(addr),
    {
        let word = addr.wrapping_add(self.offset) as *mut u64;
        // SAFETY: the word is RAM mapped at its address plus the offset (`DirectRam::new`), and
        // 8-byte aligned, since the address and the offset are. Other processors may store to it
        // meanwhile, so the load is atomic and reads it whole.
        let word = unsafe { AtomicU64::from_ptr(word) };
        word.load(Ordering::Relaxed)
    }
}

} // verus!
