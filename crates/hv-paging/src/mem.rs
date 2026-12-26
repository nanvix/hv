// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The memory that holds a page table's tables, and the allocators of their frames.

use vstd::prelude::*;

mod bump;
mod direct;
#[cfg(test)]
mod tests;

pub use bump::Bump;
pub use direct::{DirectLoad, DirectMem, DirectRam};

verus! {

/// Frames that hold tables of 512 entries each, identified by their physical addresses. The
/// memory writes these frames only when asked to.
pub trait TableMem {
    /// The frames that the memory holds, with their entries.
    spec fn contents(&self) -> Map<u64, Seq<u64>>;

    /// What the memory held after each change so far, in order. Hardware that walks the tables
    /// while they change may read any of these memories, so proofs about it follow every write,
    /// not only the states between calls.
    spec fn history(&self) -> Seq<Map<u64, Seq<u64>>>;

    /// The memory's invariant.
    spec fn inv(&self) -> bool;

    /// Entry `index` of the table at `frame`.
    fn read(&self, frame: u64, index: u64) -> (entry: u64)
        requires
            self.inv(),
            self.contents().contains_key(frame),
            index < 512,
        ensures
            entry == self.contents()[frame][index as int],
    ;

    /// Sets entry `index` of the table at `frame` to `entry`.
    fn write(&mut self, frame: u64, index: u64, entry: u64)
        requires
            old(self).inv(),
            old(self).contents().contains_key(frame),
            index < 512,
        ensures
            final(self).inv(),
            final(self).contents() == old(self).contents().insert(
                frame,
                old(self).contents()[frame].update(index as int, entry),
            ),
            final(self).history() == old(self).history().push(final(self).contents()),
    ;

    /// Takes `frame`, which an allocator just handed out, to hold a table whose entries are
    /// arbitrary.
    fn adopt(&mut self, frame: u64)
        requires
            old(self).inv(),
            frame % 0x1000 == 0,
            !old(self).contents().contains_key(frame),
        ensures
            final(self).inv(),
            final(self).contents()[frame].len() == 512,
            final(self).contents() == old(self).contents().insert(
                frame,
                final(self).contents()[frame],
            ),
            final(self).history() == old(self).history().push(final(self).contents()),
    ;

    /// Gives up `frame`, which holds no table anymore.
    fn forget(&mut self, frame: u64)
        requires
            old(self).inv(),
            old(self).contents().contains_key(frame),
        ensures
            final(self).inv(),
            final(self).contents() == old(self).contents().remove(frame),
            final(self).history() == old(self).history().push(final(self).contents()),
    ;
}

/// A source of frames for tables: it hands them out and takes them back. A page table takes an
/// allocator for each change, so that, for example, a partition's EPT draws its tables from the
/// frames that the root deposited.
pub trait FrameAlloc {
    /// The allocator's invariant.
    spec fn inv(&self) -> bool;

    /// The frames that it handed out and that haven't come back.
    spec fn used(&self) -> Set<u64>;

    /// A 4 KiB frame that isn't in use, or `None` if none is left.
    fn alloc(&mut self) -> (frame: Option<u64>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            match frame {
                Some(f) => {
                    &&& f % 0x1000 == 0
                    &&& !old(self).used().contains(f)
                    &&& final(self).used() == old(self).used().insert(f)
                },
                None => final(self).used() == old(self).used(),
            },
    ;

    /// Takes `frame` back.
    fn release(&mut self, frame: u64)
        requires
            old(self).inv(),
            old(self).used().contains(frame),
        ensures
            final(self).inv(),
            final(self).used() == old(self).used().remove(frame),
    ;
}

/// The addresses of the `n` frames of 4 KiB from address `base` on.
pub open spec fn run(base: u64, n: u64) -> Set<u64> {
    frames(base, n).to_set()
}

/// The addresses of the `n` frames of 4 KiB from address `base` on, in order.
pub open spec fn frames(base: u64, n: u64) -> Seq<u64> {
    Seq::new(n as nat, |k: int| (base + k * 0x1000) as u64)
}

/// A frame allocator that can also hand out a run of contiguous frames, for a structure that a
/// device reads whole, as AMD-Vi's 2-MByte device table (M8).
pub trait ContiguousAlloc: FrameAlloc {
    /// The first of `n` contiguous 4 KiB frames, at least one, none of which is in use, or `None`
    /// if no such run is left.
    fn alloc_run(&mut self, n: u64) -> (base: Option<u64>)
        requires
            old(self).inv(),
            1 <= n,
        ensures
            final(self).inv(),
            match base {
                Some(b) => {
                    &&& b % 0x1000 == 0
                    &&& b + n * 0x1000 <= u64::MAX
                    &&& forall|f: u64| #[trigger]
                        run(b, n).contains(f) ==> !old(self).used().contains(f)
                    &&& final(self).used() == old(self).used().union(run(b, n))
                },
                None => final(self).used() == old(self).used(),
            },
    ;
}

/// Memory whose tables other processors may be changing while it reads them, without a lock: each
/// load reads an entry whole, but says nothing about what the entry holds.
pub trait Load {
    /// Whether a load of the entry at address `at` gave `entry`. Only `load` shows it, so a walk
    /// that promises it for its record can't make the record up. It says nothing about what the
    /// memory holds.
    spec fn gave(&self, at: u64, entry: u64) -> bool;

    /// Entry `index` of the table at `frame`, in one 8-byte load.
    fn load(&self, frame: u64, index: u64) -> (entry: u64)
        requires
            index < 512,
        ensures
            self.gave((frame + 8 * index) as u64, entry),
    ;
}

} // verus!
