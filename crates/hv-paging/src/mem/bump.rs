// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A frame allocator that hands out the frames of a range in order.

use vstd::prelude::*;

use super::{ContiguousAlloc, FrameAlloc};
#[cfg(verus_only)]
use super::{frames, run};

verus! {

/// Hands out the frames of a range of physical memory in order, each one once: the frames that
/// come back aren't handed out again. hv builds its own tables with it, from frames that it sets
/// aside at boot.
pub struct Bump {
    next: u64,
    end: u64,
    #[allow(dead_code)]
    used: Ghost<Set<u64>>,
}

impl Bump {
    /// The number of frames left.
    pub closed spec fn spec_left(&self) -> nat {
        ((self.end - self.next) / 0x1000) as nat
    }

    /// An allocator of the `frames` frames from `start` on, or `None` if `start` isn't 4 KiB
    /// aligned or the frames would pass the end of the address space.
    pub fn new(start: u64, frames: u64) -> (r: Option<Self>)
        ensures
            r matches Some(b) ==> {
                &&& b.inv()
                &&& b.used() == Set::<u64>::empty()
                &&& b.spec_left() == frames
            },
            r is None ==> start % 0x1000 != 0 || start + frames * 0x1000 > u64::MAX,
    {
        proof {
            assert(start & 0xfff == 0 <==> start % 0x1000 == 0) by (bit_vector);
        }
        if start & 0xfff != 0 || frames > (u64::MAX - start) / 0x1000 {
            return None;
        }
        Some(Bump { next: start, end: start + frames * 0x1000, used: Ghost(Set::empty()) })
    }

    /// The number of frames left.
    pub fn left(&self) -> (n: u64)
        requires
            self.inv(),
        ensures
            n == self.spec_left(),
    {
        (self.end - self.next) / 0x1000
    }
}

impl FrameAlloc for Bump {
    closed spec fn inv(&self) -> bool {
        &&& self.next % 0x1000 == 0
        &&& self.next <= self.end
        &&& forall|f: u64| #[trigger] self.used@.contains(f) ==> f < self.next
    }

    closed spec fn used(&self) -> Set<u64> {
        self.used@
    }

    fn alloc(&mut self) -> (frame: Option<u64>) {
        if self.end - self.next < 0x1000 {
            return None;
        }
        let frame = self.next;
        self.next = frame + 0x1000;
        self.used = Ghost(self.used@.insert(frame));
        Some(frame)
    }

    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    fn release(&mut self, frame: u64) {
        self.used = Ghost(self.used@.remove(frame));
    }
}

impl ContiguousAlloc for Bump {
    fn alloc_run(&mut self, n: u64) -> (base: Option<u64>) {
        let left = (self.end - self.next) / 0x1000;
        if n > left {
            return None;
        }
        let base = self.next;
        proof {
            assert(n * 0x1000 <= self.end - base) by (nonlinear_arith)
                requires
                    n <= left,
                    left == (self.end - base) / 0x1000,
            ;
            assert((base + n * 0x1000) % 0x1000 == 0) by (nonlinear_arith)
                requires
                    base % 0x1000 == 0,
            ;
        }
        self.next = base + n * 0x1000;
        let ghost before = self.used@;
        self.used = Ghost(self.used@.union(run(base, n)));
        proof {
            let s = frames(base, n);
            s.to_set_ensures();
            assert forall|f: u64| #[trigger] run(base, n).contains(f) implies !before.contains(f)
                && base <= f < self.next by {
                let k = choose|k: int| 0 <= k < s.len() && s[k] == f;
                assert(base + k * 0x1000 < base + n * 0x1000) by (nonlinear_arith)
                    requires
                        0 <= k < n,
                ;
            }
        }
        Some(base)
    }
}

} // verus!
