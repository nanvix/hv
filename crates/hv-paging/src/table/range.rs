// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Mapping ranges of pages with the largest pages that their alignment allows.

use super::*;

#[cfg(verus_only)]
use super::spec::{low, translates};
#[cfg(verus_only)]
use crate::format::page_size;

#[cfg(verus_keep_ghost)]
mod proofs;

verus! {

impl<F: Format, M: TableMem> PageTable<F, M> {
    /// Maps the `pages` 4 KiB pages from `va` on to the frames from `pa` on, with `attrs`, using
    /// 1 GiB and 2 MiB pages wherever both addresses are aligned and the range covers the whole
    /// page, and the next smaller pages where a table already holds such a page's place. The range
    /// must be unmapped, within the walked bits of a 4-level table, and its frames must lie below
    /// `max_phys`. It fails only when `alloc` has no frame left for a table, and then it may have
    /// mapped a part of the range.
    pub fn map_range<A: FrameAlloc>(
        &mut self,
        alloc: &mut A,
        va: u64,
        pa: u64,
        pages: u64,
        attrs: F::Attrs,
    ) -> (r: Result<(), Error>)
        requires
            old(self).wf(),
            old(alloc).inv(),
            old(self).frames() <= old(alloc).used(),
            old(self).spec_levels() == 4,
            va % 0x1000 == 0,
            pa % 0x1000 == 0,
            low(va) + pages * 0x1000 <= 0x1_0000_0000_0000,
            pa + pages * 0x1000 <= old(self).spec_max_phys(),
            F::attrs_wf(attrs),
            forall|v: u64|
                low(va) <= #[trigger] low(v) < low(va) + pages * 0x1000 ==> old(self)@(v) is None,
        ensures
            final(self).wf(),
            final(self).same_shape(old(self)),
            final(alloc).inv(),
            final(self).frames() <= final(alloc).used(),
            final(alloc).used().difference(final(self).frames()) == old(alloc).used().difference(
                old(self).frames(),
            ),
            r is Err ==> r == Err::<(), Error>(Error::OutOfMemory),
            r is Ok ==> forall|v: u64|
                low(va) <= #[trigger] low(v) < low(va) + pages * 0x1000 ==> translates(
                    final(self)@(v),
                    v,
                    pa + (low(v) - low(va)),
                    attrs,
                ),
            r is Ok ==> forall|v: u64|
                !(low(va) <= #[trigger] low(v) < low(va) + pages * 0x1000) ==> final(self)@(v)
                    == old(self)@(v),
            old(self).synced() ==> final(self).synced(),
    {
        let mut done: u64 = 0;
        while done < pages
            invariant
                self.wf(),
                self.same_shape(old(self)),
                old(self).synced() ==> self.synced(),
                alloc.inv(),
                self.frames() <= alloc.used(),
                alloc.used().difference(self.frames()) == old(alloc).used().difference(
                    old(self).frames(),
                ),
                self.levels == 4,
                done <= pages,
                va % 0x1000 == 0,
                pa % 0x1000 == 0,
                low(va) + pages * 0x1000 <= 0x1_0000_0000_0000,
                pa + pages * 0x1000 <= self.max_phys,
                F::attrs_wf(attrs),
                forall|v: u64|
                    low(va) <= #[trigger] low(v) < low(va) + done * 0x1000 ==> translates(
                        self@(v),
                        v,
                        pa + (low(v) - low(va)),
                        attrs,
                    ),
                forall|v: u64|
                    low(va) + done * 0x1000 <= #[trigger] low(v) < low(va) + pages * 0x1000
                        ==> self@(v) is None,
                forall|v: u64|
                    !(low(va) <= #[trigger] low(v) < low(va) + pages * 0x1000) ==> self@(v) == old(
                        self,
                    )@(v),
            decreases pages - done,
        {
            proof {
                proofs::lemma_advance(va, done);
            }
            let v = va + done * 0x1000;
            let p = pa + done * 0x1000;
            let left = pages - done;
            let mut level: u64 = if self.max_leaf >= 3 && v & 0x3fff_ffff == 0 && p & 0x3fff_ffff
                == 0 && left >= 0x4_0000 {
                3
            } else if self.max_leaf >= 2 && v & 0x1f_ffff == 0 && p & 0x1f_ffff == 0 && left
                >= 0x200 {
                2
            } else {
                1
            };
            proof {
                proofs::lemma_aligned(v, p, level);
            }
            let ghost pre = *self;
            let mut r = self.map(alloc, v, level, p, attrs);
            if level == 3 && matches!(r, Err(Error::Occupied)) {
                level = 2;
                r = self.map(alloc, v, 2, p, attrs);
            }
            if level == 2 && matches!(r, Err(Error::Occupied)) {
                level = 1;
                r = self.map(alloc, v, 1, p, attrs);
            }
            proof {
                assert(pre@(v) is None);
            }
            match r {
                Ok(()) => {
                    proof {
                        let size = page_size(level as nat);
                        assert forall|x: u64| #[trigger]
                            self@(x) == if low(v) <= low(x) < low(v) + size {
                                Some(Leaf { addr: p, level, attrs })
                            } else {
                                pre@(x)
                            } by {
                            proofs::lemma_page_interval(x, v, level as nat);
                        }
                        assert forall|x: u64|
                            low(v) <= #[trigger] low(x) < low(v) + size implies translates(
                            self@(x),
                            x,
                            pa + (low(x) - low(va)),
                            attrs,
                        ) by {
                            proofs::lemma_page_interval(x, v, level as nat);
                        }
                    }
                    done +=
                    if level == 3 {
                        0x4_0000
                    } else if level == 2 {
                        0x200
                    } else {
                        1
                    };
                },
                Err(_) => return Err(Error::OutOfMemory),
            }
        }
        Ok(())
    }
}

} // verus!
