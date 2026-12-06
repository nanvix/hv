// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's hypercall page (an enlightenment fast path; docs/abi.md, "The hypercall page"). hv
//! writes the page's code in place, into the frame that the child maps at the guest page that its
//! hypercall MSR names, when the MSR enables the page or moves it. The write happens under the lock
//! that serializes the partition, memory, and VP calls, so it's atomic with respect to the child's
//! mapping calls. hv writes only into a frame that the child maps with write access, so it writes
//! only bytes that the child could write itself.

use super::*;
#[cfg(verus_only)]
use crate::ports::spec::root_page;
use hv_abi_verus::policy::hypercall_msr::{ENABLE, PAGE_SHIFT};
#[cfg(verus_only)]
use hv_spec::exit::page_mapped;
#[cfg(verus_only)]
use hv_spec::state::{HypercallPage, Partition};

#[cfg(test)]
mod tests;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Where child `p`'s hypercall page goes when its hypercall MSR changes from `old`, the child's
    /// value, to `msr`: `Ok(None)` when hv writes no page, because `msr` disables it or keeps it at
    /// the guest page where `old` enables it; `Ok(Some(page))` when hv writes it over root page
    /// `page`, by page number, the frame that the child maps with write access at the guest page
    /// that `msr` names; and `Err(())` when the child doesn't map that guest page with write access,
    /// so that it doesn't take `msr` (hv-spec's `page_mapped`).
    pub(super) fn page_target(&self, p: u64, old: u64, msr: u64, _pre: Ghost<State>) -> (r: Result<
        Option<u64>,
        (),
    >)
        requires
            self.refines(_pre@),
            inv(_pre@),
            _pre@.is_child(p as nat),
        ensures
            r is Ok == page_mapped(
                Partition {
                    hypercall_page: HypercallPage {
                        msr: old as nat,
                        .._pre@.partitions[p as nat].hypercall_page
                    },
                    .._pre@.partitions[p as nat]
                },
                msr as nat,
            ),
            r matches Ok(Some(page)) ==> root_page(self.frames@, page as nat),
            old as nat == _pre@.partitions[p as nat].hypercall_page.msr ==> (r is Ok == page_mapped(
                _pre@.partitions[p as nat],
                msr as nat,
            )),
    {
        proof {
            let part = _pre@.partitions[p as nat];
            if old as nat == part.hypercall_page.msr {
                assert(HypercallPage { msr: old as nat, ..part.hypercall_page }
                    == part.hypercall_page);
            }
        }
        let gfn = msr >> PAGE_SHIFT;
        if msr & ENABLE == 0 || (old & ENABLE != 0 && old >> PAGE_SHIFT == gfn) {
            return Ok(None);
        }
        let i = match self.slot(p) {
            Some(i) => i,
            None => return Err(()),
        };
        proof {
            assert(_pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        match self.child_at(i).space.lookup(gfn) {
            Some((frame, rights)) => {
                if !rights.write {
                    return Err(());
                }
                proof {
                    assert(_pre@.aspace(p as nat)[gfn as nat] == self.child(
                        p as nat,
                    ).space.view()[gfn as nat]);
                }
                Ok(Some(frame))
            },
            None => Err(()),
        }
    }

    /// Writes child `p`'s hypercall page where hypercall MSR value `msr` puts it, if `msr` enables
    /// the page, or moves it from where `old`, the child's value, enables it. It returns whether the
    /// child takes `msr` (hv-spec's `page_mapped`): whether the child maps the guest page that `msr`
    /// names with write access, when the page needs writing. It writes nothing when it returns
    /// false, nor when the page stays where it is or is disabled (`page_target`).
    pub fn write_page(&self, p: u64, old: u64, msr: u64, _pre: Ghost<State>) -> (ok: bool)
        requires
            self.refines(_pre@),
            inv(_pre@),
            _pre@.is_child(p as nat),
        ensures
            ok == page_mapped(
                Partition {
                    hypercall_page: HypercallPage {
                        msr: old as nat,
                        .._pre@.partitions[p as nat].hypercall_page
                    },
                    .._pre@.partitions[p as nat]
                },
                msr as nat,
            ),
    {
        match self.page_target(p, old, msr, _pre) {
            Ok(Some(page)) => {
                self.vps.write_hypercall_page(&self.frames, page);
                true
            },
            Ok(None) => true,
            Err(()) => false,
        }
    }
}

} // verus!
