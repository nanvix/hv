// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's hypercall page and reference TSC page (enlightenment fast paths; docs/abi.md, "The
//! hypercall page" and "The reference TSC page"). hv writes a page in place, into the frame that
//! the child maps at the guest page that the page's MSR names, when the MSR enables the page or
//! moves it: the hypercall page's code, or the reference TSC page's scale. The write happens under
//! the lock that serializes the partition, memory, and VP calls, so it's atomic with respect to
//! the child's mapping calls. hv writes only into a frame that the child maps with write access,
//! so it writes only bytes that the child could write itself.

#[cfg(verus_only)]
use super::spec::{mapped_writable, page_placed, page_stored, places};
use super::*;
use crate::ports::Stores;
#[cfg(verus_only)]
use crate::ports::spec::{
    hypercall_frame, lemma_hypercall_frame, lemma_tsc_frame, root_page, tsc_frame,
};
use hv_abi_verus::policy::hypercall_msr::{ENABLE, LOCKED, PAGE_SHIFT, RESERVED};
use hv_abi_verus::policy::reference_tsc_msr;
use hv_abi_verus::policy::{MSR_GUEST_OS_ID, MSR_HYPERCALL, MSR_REFERENCE_TSC};
#[cfg(verus_only)]
use hv_spec::exit::time::{tsc_page_gfn, tsc_page_mapped, tsc_page_write_valid};
#[cfg(verus_only)]
use hv_spec::exit::{page_gfn, page_mapped, page_write_valid};
#[cfg(verus_only)]
use hv_spec::state::{HypercallPage, Partition};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(test)]
mod tests;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Where child `p`'s hypercall page goes when its hypercall MSR changes from `old`, the child's
    /// value, to `msr`: `Ok(None)` when hv writes no page, because `msr` disables it or keeps it at
    /// the guest page where `old` enables it; `Ok(Some(page))` when hv writes it over root page
    /// `page`, by page number, the frame that the child maps with write access at the guest page
    /// that `msr` names (`spec::mapped_writable`); and `Err(())` when the child doesn't map that
    /// guest page with write access, so that it doesn't take `msr` (hv-spec's `page_mapped`). The
    /// reference TSC MSR places its page by the same bits, so its page goes where this says too
    /// (`tsc_target`).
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
            r matches Ok(Some(page)) ==> mapped_writable(
                _pre@.partitions[p as nat],
                page_gfn(msr as nat),
                page as nat,
            ),
            old as nat == _pre@.partitions[p as nat].hypercall_page.msr ==> (r is Ok == page_mapped(
                _pre@.partitions[p as nat],
                msr as nat,
            )),
            r is Ok ==> (r matches Ok(Some(_)) <==> places(old as nat, msr as nat)),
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

    /// Where child `p`'s reference TSC page goes when its reference TSC MSR changes from `old`, the
    /// child's value, to `msr`, as `page_target` decides for the hypercall page, since the MSRs
    /// place their pages by the same bits: `Err(())` when the child doesn't take `msr`, whose page
    /// it doesn't map with write access (hv-spec's `time::tsc_page_mapped`), and `Ok(Some(page))`
    /// when hv writes the page over `page`, the frame that the child maps with write access at the
    /// guest page that `msr` names.
    pub(super) fn tsc_target(&self, p: u64, old: u64, msr: u64, _pre: Ghost<State>) -> (r: Result<
        Option<u64>,
        (),
    >)
        requires
            self.refines(_pre@),
            inv(_pre@),
            _pre@.is_child(p as nat),
            old as nat == _pre@.partitions[p as nat].hypercall_page.reference_tsc,
        ensures
            r is Ok == tsc_page_mapped(_pre@.partitions[p as nat], msr as nat),
            r matches Ok(Some(page)) ==> root_page(self.frames@, page as nat),
            r matches Ok(Some(page)) ==> mapped_writable(
                _pre@.partitions[p as nat],
                tsc_page_gfn(msr as nat),
                page as nat,
            ),
            r is Ok ==> (r matches Ok(Some(_)) <==> places(old as nat, msr as nat)),
    {
        proof {
            proofs::lemma_tsc_target(_pre@.partitions[p as nat], old as nat, msr as nat);
        }
        self.page_target(p, old, msr, _pre)
    }

    /// A WRMSR of the synthetic MSR `msr` that places a page, `MSR_GUEST_OS_ID`, `MSR_HYPERCALL`, or
    /// `MSR_REFERENCE_TSC`, with `value`, by a VP of child `p` whose MSR policy holds `msr`: the
    /// partition's part of hv-spec's `exit::page_access`, or of `exit::time::time_access` for the
    /// reference TSC MSR, which DispatchVp's glue makes under the lock that serializes the
    /// partition, memory, and VP calls. As in hv-spec's model of the exit, it doesn't ask whether
    /// hv keeps the page, which the run can't tell from the one MSR that the policy covers. The
    /// guest OS ID takes any value. The hypercall MSR takes a value that sets no reserved bit,
    /// while it isn't locked, and whose page, if it enables the page or moves it, the child maps
    /// with write access, where hv writes the page's code (`page_write_valid`). The reference TSC
    /// MSR takes one likewise, which has no lock bit (`time::tsc_page_write_valid`). It returns
    /// whether the child takes `value`, the state after the write, where only the page changed,
    /// and, where the write places the page anew (`spec::page_placed`), the evidence of the page's
    /// stores into the frame that the child maps there (`spec::page_stored`): the hypercall page's
    /// code, or a reference TSC page with the scale for the platform's TSC. The VP's completion, or
    /// its #GP, is the run's.
    pub fn write_page_msr(&mut self, p: u64, msr: u32, value: u64, pre: Ghost<State>) -> (r: (
        bool,
        Ghost<State>,
        Option<Stores>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
            pre@.is_child(p as nat),
            msr == MSR_GUEST_OS_ID || msr == MSR_HYPERCALL || msr == MSR_REFERENCE_TSC,
        ensures
            final(self).refines(r.1@),
            o1::call::kept(*final(self), *old(self)),
            r.2 is Some == (r.0 && page_placed(pre@.partitions[p as nat], msr, value as nat)),
            r.2 matches Some(s) ==> page_stored(
                pre@.partitions[p as nat],
                msr,
                value as nat,
                pre@.platform.tsc_frequency,
                V::backend(),
                s,
            ),
            ({
                let part = pre@.partitions[p as nat];
                let page = part.hypercall_page;
                &&& r.0 == if msr == MSR_GUEST_OS_ID {
                    true
                } else if msr == MSR_HYPERCALL {
                    page_write_valid(part, value as nat)
                } else {
                    tsc_page_write_valid(part, value as nat)
                }
                &&& r.1@ == if r.0 {
                    pre@.with_partition(
                        p as nat,
                        Partition {
                            hypercall_page: if msr == MSR_GUEST_OS_ID {
                                HypercallPage { guest_os_id: value as nat, ..page }
                            } else if msr == MSR_HYPERCALL {
                                HypercallPage { msr: value as nat, ..page }
                            } else {
                                HypercallPage { reference_tsc: value as nat, ..page }
                            },
                            ..part
                        },
                    )
                } else {
                    pre@
                }
            }),
    {
        let i = match self.slot(p) {
            Some(i) => i,
            None => return (false, pre, None),
        };
        let slot = i as u16;
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        if msr == MSR_REFERENCE_TSC {
            return self.write_tsc_msr(p, slot, value, pre);
        }
        let (guest_os_id, old) = self.vps.page_msrs(slot);
        let mut stores = None;
        if msr == MSR_HYPERCALL {
            if value & RESERVED != 0 || old & LOCKED != 0 {
                return (false, pre, None);
            }
            match self.page_target(p, old, value, pre) {
                Ok(Some(frame)) => {
                    let ghost aspace = pre@.partitions[p as nat].aspace;
                    assert(hypercall_frame(aspace, value as nat, frame as nat)) by {
                        lemma_hypercall_frame(aspace, value as nat, frame as nat);
                    }
                    stores =
                    Some(
                        self.vps.write_hypercall_page(
                            &self.frames,
                            frame,
                            Ghost(aspace),
                            Ghost(value as nat),
                        ),
                    );
                },
                Ok(None) => {},
                Err(()) => return (false, pre, None),
            }
        }
        let reference_tsc = self.vps.tsc_page_msr(slot);
        let ghost before = *self;
        proof {
            lemma_tsc_frame(pre@.partitions[p as nat].aspace, reference_tsc as nat, None);
        }
        if msr == MSR_GUEST_OS_ID {
            self.vps.set_page_msrs(
                &self.frames,
                slot,
                (value, old),
                reference_tsc,
                None,
                None,
                self.tsc_hz,
                Ghost(pre@.partitions[p as nat].aspace),
            );
        } else {
            self.vps.set_page_msrs(
                &self.frames,
                slot,
                (guest_os_id, value),
                reference_tsc,
                None,
                None,
                self.tsc_hz,
                Ghost(pre@.partitions[p as nat].aspace),
            );
        }
        let ghost page = self.vps.hypercall_page(p as nat);
        proof {
            proofs::lemma_page_set(before, *self, pre@, p as nat, page);
        }
        (
            true,
            Ghost(
                pre@.with_partition(
                    p as nat,
                    Partition { hypercall_page: page, ..pre@.partitions[p as nat] },
                ),
            ),
            stores,
        )
    }

    /// `write_page_msr`'s WRMSR of the reference TSC MSR with `value`, by a VP of child `p`, in
    /// slot `slot`: the child takes `value` if it sets no reserved bit, and if its page, when it
    /// enables the page or moves it, is one that the child maps with write access, where hv writes
    /// the reference TSC page first (`time::tsc_page_write_valid`), with the scale for the
    /// platform's TSC, whose stores' evidence it returns.
    fn write_tsc_msr(&mut self, p: u64, slot: u16, value: u64, pre: Ghost<State>) -> (r: (
        bool,
        Ghost<State>,
        Option<Stores>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
            pre@.is_child(p as nat),
            old(self).live(p as nat),
            slot as u64 == p,
            pre@.partitions[p as nat] == old(self).child_view(p as nat),
        ensures
            final(self).refines(r.1@),
            o1::call::kept(*final(self), *old(self)),
            r.2 is Some == (r.0 && page_placed(
                pre@.partitions[p as nat],
                MSR_REFERENCE_TSC,
                value as nat,
            )),
            r.2 matches Some(s) ==> page_stored(
                pre@.partitions[p as nat],
                MSR_REFERENCE_TSC,
                value as nat,
                pre@.platform.tsc_frequency,
                V::backend(),
                s,
            ),
            ({
                let part = pre@.partitions[p as nat];
                &&& r.0 == tsc_page_write_valid(part, value as nat)
                &&& r.1@ == if r.0 {
                    pre@.with_partition(
                        p as nat,
                        Partition {
                            hypercall_page: HypercallPage {
                                reference_tsc: value as nat,
                                ..part.hypercall_page
                            },
                            ..part
                        },
                    )
                } else {
                    pre@
                }
            }),
    {
        let old = self.vps.tsc_page_msr(slot);
        if value & reference_tsc_msr::RESERVED != 0 {
            return (false, pre, None);
        }
        let page = match self.tsc_target(p, old, value, pre) {
            Ok(page) => page,
            Err(()) => return (false, pre, None),
        };
        let msrs = self.vps.page_msrs(slot);
        let ghost before = *self;
        let ghost aspace = pre@.partitions[p as nat].aspace;
        assert(tsc_frame(aspace, value as nat, page)) by {
            lemma_tsc_frame(aspace, value as nat, page);
        }
        let stores = self.vps.set_page_msrs(
            &self.frames,
            slot,
            msrs,
            value,
            page,
            None,
            self.tsc_hz,
            Ghost(aspace),
        );
        let ghost page = self.vps.hypercall_page(p as nat);
        proof {
            proofs::lemma_page_set(before, *self, pre@, p as nat, page);
        }
        (
            true,
            Ghost(
                pre@.with_partition(
                    p as nat,
                    Partition { hypercall_page: page, ..pre@.partitions[p as nat] },
                ),
            ),
            stores,
        )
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
                let ghost aspace = _pre@.partitions[p as nat].aspace;
                assert(hypercall_frame(aspace, msr as nat, page as nat)) by {
                    lemma_hypercall_frame(aspace, msr as nat, page as nat);
                }
                self.vps.write_hypercall_page(&self.frames, page, Ghost(aspace), Ghost(msr as nat));
                true
            },
            Ok(None) => true,
            Err(()) => false,
        }
    }
}

} // verus!
