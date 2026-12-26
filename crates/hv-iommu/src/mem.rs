// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The memory of hv's VT-d tables: root and context tables, second-stage tables, and
//! invalidation queues, in frames that hv reaches through a mapping of physical memory. A unit
//! that reports that it doesn't snoop its table walks (ECAP_REG.C = 0) may read memory past the CPU
//! caches, so the memory writes each changed line back from them. QEMU's unit reports that too, but
//! it's emulated, and reads through the host's caches.

use hv_paging::mem::TableMem;
use vstd::prelude::*;

#[cfg(test)]
mod tests;

verus! {

/// Table frames that hv reaches at their physical address plus a fixed offset. Trusted
/// (docs/TRUSTED.md): it reads and writes the frames through raw pointers, and assumes that they
/// hold what its contents say, as the units read them. Its history is ghost bookkeeping: each
/// change records the new contents.
pub struct VtdMem {
    offset: u64,
    flush: bool,
    // Only ghost code reads the contents and the history, and plain builds erase them.
    #[allow(dead_code)]
    contents: Ghost<Map<u64, Seq<u64>>>,
    #[allow(dead_code)]
    history: Ghost<Seq<Map<u64, Seq<u64>>>>,
}

impl VtdMem {
    /// Memory that holds no table yet, reaches frame `f` at `f + offset`, and writes each change
    /// back to memory if `flush`.
    ///
    /// # Safety
    ///
    /// Each frame that the memory adopts must be RAM that hv uses for nothing else until the
    /// memory forgets it, mapped read-write and write-back at its address plus `offset` for as
    /// long as the memory holds it. `flush` must be set unless every unit that reads the frames
    /// snoops its table walks (ECAP_REG.C = 1), and with `flush`, CPUID must report `clflush`
    /// (CPUID.01H:EDX\[19\]).
    #[verifier::external_body]
    pub unsafe fn new(offset: u64, flush: bool) -> (mem: Self)
        ensures
            mem.inv(),
            mem.contents() == Map::<u64, Seq<u64>>::empty(),
    {
        VtdMem { offset, flush, contents: Ghost::assume_new(), history: Ghost::assume_new() }
    }
}

impl TableMem for VtdMem {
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
        // Units walk the tables while hv changes them, so each entry changes in one store.
        unsafe { slot.write_volatile(entry) };
        if self.flush {
            // SAFETY: `slot` is mapped (see above), and `new`'s caller vouched that CPUID reports
            // `clflush` when `flush` is set. `clflush` writes the line back to memory and drops
            // it from the CPU caches. Intel's processors order it with later writes (SDM Vol.
            // 2A), so the line reaches memory before hv's next register write tells a unit to
            // look. AMD's don't order it with writes to other lines (APM Vol. 3), but AMD's
            // IOMMUs read hv's tables and command buffers coherently, and so do VT-d units there,
            // which hv assumes are emulated on any processor that isn't Intel's, so none of them
            // needs the flush (docs/TRUSTED.md).
            unsafe { hv_intrinsics::cpu::clflush(slot as u64) };
        }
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
