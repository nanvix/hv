// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's hypercall page (an enlightenment fast path; docs/abi.md, "The hypercall page"). hv
//! writes the page's code in place, into the frame that the child maps at the guest page that its
//! hypercall MSR names, when the MSR enables the page or moves it. The write happens under the lock
//! that serializes the partition, memory, and VP calls, so it's atomic with respect to the child's
//! mapping calls. hv writes only into a frame that the child maps with write access, so it writes
//! only bytes that the child could write itself.

use super::*;
use hv_abi_verus::policy::hypercall_msr::{ENABLE, PAGE_SHIFT};
#[cfg(verus_only)]
use hv_spec::exit::page_mapped;
#[cfg(verus_only)]
use hv_spec::state::{HypercallPage, Partition};

#[cfg(test)]
mod tests;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Writes child `p`'s hypercall page where hypercall MSR value `msr` puts it, if `msr` enables
    /// the page, or moves it from where `old`, the child's value, enables it. It returns whether the
    /// child takes `msr` (hv-spec's `page_mapped`): whether the child maps the guest page that `msr`
    /// names with write access, when the page needs writing. It writes nothing when it returns
    /// false, nor when the page stays where it is or is disabled.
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
        let gfn = msr >> PAGE_SHIFT;
        if msr & ENABLE == 0 || (old & ENABLE != 0 && old >> PAGE_SHIFT == gfn) {
            return true;
        }
        let i = match self.slot(p) {
            Some(i) => i,
            None => return false,
        };
        proof {
            assert(_pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        match self.child_at(i).space.lookup(gfn) {
            Some((frame, rights)) => {
                if !rights.write {
                    return false;
                }
                proof {
                    assert(_pre@.aspace(p as nat)[gfn as nat] == self.child(
                        p as nat,
                    ).space.view()[gfn as nat]);
                }
                self.vps.write_hypercall_page(&self.frames, frame);
                true
            },
            None => false,
        }
    }
}

} // verus!
