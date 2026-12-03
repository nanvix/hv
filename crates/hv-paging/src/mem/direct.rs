// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Tables in frames that hv reaches through a mapping of physical memory.

use vstd::prelude::*;

use super::TableMem;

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
        let entry = frame.wrapping_add(self.offset).wrapping_add(index * 8) as *const u64;
        // SAFETY: the memory holds `frame`, so it's mapped at `frame + offset` (`new`), and
        // `index < 512` keeps the entry in it.
        unsafe { entry.read_volatile() }
    }

    #[verifier::external_body]
    fn write(&mut self, frame: u64, index: u64, entry: u64) {
        let slot = frame.wrapping_add(self.offset).wrapping_add(index * 8) as *mut u64;
        // SAFETY: as in `read`; the mapping is writable, and hv uses the frame for nothing else.
        // Hardware walks the tables while hv changes them, so each entry changes in one store.
        unsafe { slot.write_volatile(entry) }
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

} // verus!
