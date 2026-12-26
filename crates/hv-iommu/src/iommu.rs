// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's VT-d (docs/PLAN.md §4.2, §4.5): every unit, each translating with one set of root and
//! context tables, which send every requester to the root's identity domain. A deposit hides
//! frames from the domain and then drains every unit; a withdrawal reveals frames, which needs
//! neither memory nor an invalidation.

use crate::caps::{AW_4_LEVEL, Caps};
use crate::command::Timeout;
use crate::context::ROOT_DID;
use crate::descriptor;
use crate::domain::Domain;
use crate::fault::Fault;
use crate::regs::Bus;
use crate::second_stage::SecondStage;
use crate::tables::{OutOfMemory, Tables};
use crate::unit::Unit;
use alloc::vec::Vec;
use hv_paging::mem::{FrameAlloc, TableMem};
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::descriptor::spec::{Desc, IotlbInvalidation, decode, drain_all};
#[cfg(verus_only)]
use crate::dma::{outcome, width};
#[cfg(verus_only)]
use hv_hwspec::addr::PhysMem;
#[cfg(verus_only)]
use hv_hwspec::bits::bit;
#[cfg(verus_only)]
use hv_hwspec::vtd::{DmaRequest, dma_outcome};
#[cfg(verus_only)]
use hv_paging::table::spec::agrees;

pub mod port;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A unit with capabilities `caps` can translate with tables and pages below `limit`, and pages
/// of up to `max_leaf` levels: `limit` is at most 2^HAW, and the unit supports 4-level tables
/// and those pages.
pub open spec fn fits(caps: Caps, limit: u64, max_leaf: u64) -> bool {
    &&& 12 <= caps.haw <= 52
    &&& limit <= 1u64 << caps.haw
    &&& bit(caps.sagaw, AW_4_LEVEL)
    &&& max_leaf >= 2 ==> caps.page_2m
    &&& max_leaf >= 3 ==> caps.page_1g
}

/// Checks that a unit with capabilities `caps` can translate with tables and pages below `limit`,
/// and pages of up to `max_leaf` levels.
pub fn check_fits(caps: &Caps, limit: u64, max_leaf: u64) -> (ok: bool)
    ensures
        ok == fits(*caps, limit, max_leaf),
{
    if caps.haw < 12 || caps.haw > 52 || limit > 1u64 << caps.haw {
        return false;
    }
    caps.sagaw & (1u64 << AW_4_LEVEL) != 0 && (max_leaf < 2 || caps.page_2m) && (max_leaf < 3
        || caps.page_1g)
}

/// What a unit reports through its fault registers (§7.1.3): a DMA fault that it recorded, or
/// that it dropped faults because its fault-recording registers were full.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DmaFault {
    /// Unit `unit` recorded `fault`.
    Recorded { unit: usize, fault: Fault },
    /// Unit `unit` dropped faults: its fault-recording registers were full (FSTS_REG.PFO).
    Lost { unit: usize },
}

/// hv's units, its tables below `limit`, the identity domain that they reference, the bound that
/// the domain was built with, the hidden frames whose translations the units may still cache, and
/// how many drains have succeeded.
pub struct Iommu<B: Bus, M: TableMem, A: FrameAlloc> {
    tables: Tables<M>,
    domain: Domain<SecondStage, M, A>,
    units: Vec<Unit<B, M>>,
    bound: u64,
    // Only ghost code reads these, and plain builds erase them.
    #[allow(dead_code)]
    limit: Ghost<u64>,
    #[allow(dead_code)]
    stale: Ghost<Set<nat>>,
    #[allow(dead_code)]
    drains: Ghost<nat>,
}

impl<B: Bus, M: TableMem, A: FrameAlloc> Iommu<B, M, A> {
    /// The tables reference the domain, and every unit translates with them and fits them.
    /// Stale frames are hidden ones.
    pub closed spec fn wf(&self) -> bool {
        &&& self.tables.wf(self.limit@)
        &&& self.domain.wf()
        &&& self.tables.spec_slptp() == self.domain.spec_root()
        &&& self.domain.spec_max_phys() <= self.limit@
        &&& forall|i: int|
            0 <= i < self.units@.len() ==> {
                &&& #[trigger] self.units@[i].wf()
                &&& self.units@[i].hw().rta == self.tables.spec_root()
                &&& fits(self.units@[i].spec_caps(), self.limit@, self.domain.spec_max_leaf())
            }
        &&& self.stale@ <= self.domain.hidden()
        &&& self.tables.frames() <= self.domain.others()
    }

    /// The frames that the root's devices may reach, each at itself.
    pub closed spec fn mapped(&self) -> Set<nat> {
        self.domain.mapped()
    }

    /// The frames that deposits hid from the domain.
    pub closed spec fn hidden(&self) -> Set<nat> {
        self.domain.hidden()
    }

    /// The hidden frames whose translations the units may still cache: those hidden since the
    /// last drain.
    pub closed spec fn stale(&self) -> Set<nat> {
        self.stale@
    }

    /// How many drains have succeeded since `new`: each one emptied the stale frames.
    pub closed spec fn drains(&self) -> nat {
        self.drains@
    }

    /// The units.
    pub closed spec fn units(&self) -> Seq<Unit<B, M>> {
        self.units@
    }

    pub closed spec fn spec_root(&self) -> u64 {
        self.tables.spec_root()
    }

    /// The bound on the tables' and pages' addresses.
    pub closed spec fn limit(&self) -> u64 {
        self.limit@
    }

    /// The first frame past those that the domain mapped when `boot::start` built it.
    pub closed spec fn spec_bound(&self) -> u64 {
        self.bound
    }

    /// The domain's largest pages.
    pub closed spec fn max_leaf(&self) -> u64 {
        self.domain.spec_max_leaf()
    }

    /// The memory of the root and context tables, and of the domain's tables.
    pub closed spec fn tables_contents(&self) -> Map<u64, Seq<u64>> {
        self.tables.contents()
    }

    pub closed spec fn domain_contents(&self) -> Map<u64, Seq<u64>> {
        self.domain.contents()
    }

    /// The memory of every table that the units walk: the root and context tables, and the
    /// domain's, whose frames differ (`lemma_tables`).
    pub closed spec fn memory(&self) -> Map<u64, Seq<u64>> {
        self.tables.contents().union_prefer_right(self.domain.contents())
    }

    /// How many writes to the domain's tables took this VT-d's to `new`'s.
    pub closed spec fn writes(&self, new: &Self) -> nat {
        self.domain.writes(&new.domain)
    }

    /// The memory of every table that the units walk after the first `j` writes that took this
    /// VT-d's tables to `new`'s: the domain's tables as those writes left them, and the root and
    /// context tables, which hides and reveals keep (`lemma_written_ends`).
    pub closed spec fn memory_after(&self, new: &Self, j: nat) -> Map<u64, Seq<u64>> {
        self.domain.after(&new.domain, j).union_prefer_right(self.tables.contents())
    }

    /// The frames that the domain's allocator handed out and that haven't come back: those of
    /// every table that the units walk, among others.
    pub closed spec fn used(&self) -> Set<u64> {
        self.domain.used()
    }

    /// `new` is this VT-d after hides, reveals, drains, and fault reads: as many units, each with
    /// the same capabilities and root table pointer (`like_units`), the same tables, limit, and
    /// bound, and a domain that keeps every entry of this domain's tables that references a table.
    pub closed spec fn kept_by(&self, new: &Self) -> bool {
        &&& like_units(self.units@, new.units@)
        &&& new.tables == self.tables
        &&& new.limit@ == self.limit@
        &&& new.bound == self.bound
        &&& self.domain.kept_by(&new.domain)
    }

    /// `new` is this VT-d after `next_fault` returned `r`: if unit `unit` recorded `fault`, hv
    /// took it from one of that unit's records and cleared that record and no other
    /// (`fault::spec::took`); the other units' faults, and every unit's if hv took no fault, are
    /// as they were.
    pub open spec fn took(&self, new: &Self, r: Option<DmaFault>) -> bool {
        &&& new.units().len() == self.units().len()
        &&& match r {
            Some(DmaFault::Recorded { unit, fault }) => {
                &&& unit < self.units().len()
                &&& crate::fault::spec::took(
                    self.units()[unit as int].faults(),
                    new.units()[unit as int].faults(),
                    Some(fault),
                )
                &&& forall|j: int|
                    0 <= j < self.units().len() && j != unit ==> #[trigger] new.units()[j].faults()
                        == self.units()[j].faults()
            },
            _ => forall|j: int|
                0 <= j < self.units().len() ==> #[trigger] new.units()[j].faults()
                    == self.units()[j].faults(),
        }
    }

    /// hv's VT-d with `tables`, below `limit`, which reference `domain`, built over the frames
    /// below `bound`, and no unit yet. The tables' frames came from the domain's allocator
    /// (`Domain::context_tables`).
    pub fn new(
        tables: Tables<M>,
        domain: Domain<SecondStage, M, A>,
        limit: Ghost<u64>,
        bound: u64,
    ) -> (iommu: Self)
        requires
            tables.wf(limit@),
            domain.wf(),
            tables.spec_slptp() == domain.spec_root(),
            domain.spec_max_phys() <= limit@,
            tables.frames() <= domain.others(),
        ensures
            iommu.wf(),
            iommu.units().len() == 0,
            iommu.mapped() == domain.mapped(),
            iommu.hidden() == domain.hidden(),
            iommu.stale() == Set::<nat>::empty(),
            iommu.drains() == 0,
            iommu.spec_root() == tables.spec_root(),
            iommu.limit() == limit@,
            iommu.spec_bound() == bound,
            iommu.max_leaf() == domain.spec_max_leaf(),
            iommu.tables_contents() == tables.contents(),
            iommu.domain_contents() == domain.contents(),
    {
        Iommu {
            tables,
            domain,
            units: Vec::new(),
            bound,
            limit,
            stale: Ghost(Set::empty()),
            drains: Ghost(0),
        }
    }

    /// The root table, which every unit must translate with.
    pub fn root(&self) -> (root: u64)
        requires
            self.wf(),
        ensures
            root == self.spec_root(),
            root & 0xfff == 0,
    {
        proof {
            self.tables.lemma_root(self.limit@);
        }
        self.tables.root()
    }

    /// The first frame past those that the domain mapped when `boot::start` built it, which the
    /// root's identity domain takes as its bound.
    pub fn bound(&self) -> (bound: u64)
        ensures
            bound == self.spec_bound(),
    {
        self.bound
    }

    /// Adds `unit`, which `Unit::start` pointed at the root table, while no frame is hidden. The
    /// unit's takeover emptied its caches, and since then the domain has mapped what it maps now,
    /// so the unit caches only translations of mapped frames. A unit that joined after a hide
    /// could still cache a hidden frame's translation, which no drain before it joined reached.
    pub fn add(&mut self, unit: Unit<B, M>)
        requires
            old(self).wf(),
            old(self).hidden() == Set::<nat>::empty(),
            unit.wf(),
            unit.hw().rta == old(self).spec_root(),
            fits(unit.spec_caps(), old(self).limit(), old(self).max_leaf()),
        ensures
            final(self).wf(),
            final(self).units() == old(self).units().push(unit),
            final(self).mapped() == old(self).mapped(),
            final(self).hidden() == old(self).hidden(),
            final(self).stale() == old(self).stale(),
            final(self).drains() == old(self).drains(),
            final(self).spec_root() == old(self).spec_root(),
            final(self).limit() == old(self).limit(),
            final(self).spec_bound() == old(self).spec_bound(),
            final(self).max_leaf() == old(self).max_leaf(),
            final(self).tables_contents() == old(self).tables_contents(),
            final(self).domain_contents() == old(self).domain_contents(),
    {
        self.units.push(unit);
    }

    /// Hides frame `frame`, which the domain maps, from the root's devices. The units may still
    /// cache its translation until the next drain. If it runs out of tables, nothing changes.
    /// Either way, it keeps the tables, and `written` accounts for each write to them.
    pub fn hide(&mut self, frame: u64) -> (r: Result<(), OutOfMemory>)
        requires
            old(self).wf(),
            old(self).mapped().contains(frame as nat),
        ensures
            final(self).wf(),
            old(self).kept_by(final(self)),
            final(self).units() == old(self).units(),
            final(self).spec_root() == old(self).spec_root(),
            final(self).tables_contents() == old(self).tables_contents(),
            final(self).drains() == old(self).drains(),
            r is Ok ==> {
                &&& final(self).mapped() == old(self).mapped().remove(frame as nat)
                &&& final(self).hidden() == old(self).hidden().insert(frame as nat)
                &&& final(self).stale() == old(self).stale().insert(frame as nat)
            },
            r is Err ==> {
                &&& final(self).mapped() == old(self).mapped()
                &&& final(self).hidden() == old(self).hidden()
                &&& final(self).stale() == old(self).stale()
            },
            old(self).written(final(self)),
    {
        let r = self.domain.hide(frame);
        if r.is_ok() {
            self.stale = Ghost(self.stale@.insert(frame as nat));
        }
        r
    }

    /// Reveals frame `frame`, which the domain hid, to the root's devices again. It needs no
    /// memory and no invalidation: units cache no absent translation (`CAP_REG.CM` = 0). It
    /// keeps the tables, and `written` accounts for its write to them.
    pub fn reveal(&mut self, frame: u64)
        requires
            old(self).wf(),
            old(self).hidden().contains(frame as nat),
        ensures
            final(self).wf(),
            old(self).kept_by(final(self)),
            final(self).units() == old(self).units(),
            final(self).spec_root() == old(self).spec_root(),
            final(self).tables_contents() == old(self).tables_contents(),
            final(self).mapped() == old(self).mapped().insert(frame as nat),
            final(self).hidden() == old(self).hidden().remove(frame as nat),
            final(self).stale() == old(self).stale().remove(frame as nat),
            final(self).drains() == old(self).drains(),
            old(self).written(final(self)),
    {
        self.domain.reveal(frame);
        self.stale = Ghost(self.stale@.remove(frame as nat));
    }

    /// Has every unit invalidate the identity domain's IOTLB entries, draining reads and writes,
    /// and waits until each has: then no unit caches a hidden frame's translation, and no DMA
    /// through one is in flight, and one more drain has succeeded. A `Timeout` leaves the units
    /// unusable, and hv must stop. Either way, it keeps the tables, the domain, and what the units'
    /// caches' bounds read of the units (`kept_by`).
    pub fn drain(&mut self) -> (r: Result<(), Timeout>)
        requires
            old(self).wf(),
        ensures
            final(self).mapped() == old(self).mapped(),
            final(self).hidden() == old(self).hidden(),
            final(self).spec_root() == old(self).spec_root(),
            final(self).tables_contents() == old(self).tables_contents(),
            final(self).domain_contents() == old(self).domain_contents(),
            final(self).memory() == old(self).memory(),
            old(self).kept_by(final(self)),
            like_units(old(self).units(), final(self).units()),
            final(self).drains() == if r is Ok {
                old(self).drains() + 1
            } else {
                old(self).drains()
            },
            r is Ok ==> {
                &&& final(self).wf()
                &&& final(self).stale() == Set::<nat>::empty()
                &&& final(self).units().len() == old(self).units().len()
                &&& forall|i: int|
                    0 <= i < final(self).units().len() ==> drained(
                        old(self).units()[i],
                        #[trigger] final(self).units()[i],
                    )
            },
            r is Err ==> final(self).stale() == old(self).stale(),
    {
        proof {
            self.domain.lemma_kept_self();
        }
        let descs = [descriptor::iotlb_domain(ROOT_DID)];
        let mut i: usize = 0;
        while i < self.units.len()
            invariant
                self.tables == old(self).tables,
                self.domain == old(self).domain,
                self.limit == old(self).limit,
                self.stale == old(self).stale,
                self.drains == old(self).drains,
                self.units@.len() == old(self).units@.len(),
                i <= self.units@.len(),
                old(self).wf(),
                old(self).domain.kept_by(&old(self).domain),
                descs@.len() == 1,
                decode(descs@[0]) == Some(
                    Desc::Iotlb(IotlbInvalidation::Domain { did: ROOT_DID }, drain_all()),
                ),
                forall|j: int|
                    0 <= j < self.units@.len() ==> {
                        &&& #[trigger] self.units@[j].wf()
                        &&& self.units@[j].hw().rta == self.tables.spec_root()
                        &&& fits(
                            self.units@[j].spec_caps(),
                            self.limit@,
                            self.domain.spec_max_leaf(),
                        )
                    },
                forall|j: int|
                    0 <= j < i ==> drained(old(self).units@[j], #[trigger] self.units@[j]),
                forall|j: int|
                    i <= j < self.units@.len() ==> #[trigger] self.units@[j] == old(self).units@[j],
            decreases self.units@.len() - i,
        {
            let ghost prev = self.units@;
            let mut unit = self.units.remove(i);
            let ghost before = unit;
            proof {
                assert(before == prev[i as int]);
                assert(prev[i as int].wf());
            }
            let r = unit.invalidate(&descs);
            self.units.insert(i, unit);
            proof {
                assert(self.units@ =~= prev.update(i as int, unit));
            }
            if r.is_err() {
                proof {
                    proofs::lemma_like_drained(old(self).units@, prev, i as int);
                    proofs::lemma_like_update(old(self).units@, prev, i as int, unit);
                }
                return Err(Timeout);
            }
            proof {
                let pre = old(self).units@[i as int];
                let post = self.units@[i as int];
                let n = pre.hw().submitted.len() as int;
                assert(post.hw().submitted.take(n + 1) == pre.hw().submitted + descs@);
                assert(post.hw().submitted.take(n) =~= pre.hw().submitted);
                assert(post.hw().submitted.take(n + 1)[n] == post.hw().submitted[n]);
            }
            i += 1;
        }
        proof {
            proofs::lemma_like_drained(old(self).units@, self.units@, self.units@.len() as int);
        }
        self.stale = Ghost(Set::empty());
        self.drains = Ghost(self.drains@ + 1);
        Ok(())
    }

    /// Takes a fault that unit `i` recorded, if any, and clears its record. The tables and the
    /// domain don't change.
    pub fn take_fault(&mut self, i: usize) -> (fault: Option<Fault>)
        requires
            old(self).wf(),
            i < old(self).units().len(),
        ensures
            final(self).wf(),
            final(self).units().len() == old(self).units().len(),
            final(self).mapped() == old(self).mapped(),
            final(self).hidden() == old(self).hidden(),
            final(self).stale() == old(self).stale(),
            final(self).drains() == old(self).drains(),
            final(self).spec_root() == old(self).spec_root(),
            final(self).tables_contents() == old(self).tables_contents(),
            final(self).domain_contents() == old(self).domain_contents(),
            final(self).memory() == old(self).memory(),
            crate::fault::spec::took(
                old(self).units()[i as int].faults(),
                final(self).units()[i as int].faults(),
                fault,
            ),
            forall|j: int|
                0 <= j < old(self).units().len() && j != i
                    ==> #[trigger] final(self).units()[j].faults() == old(self).units()[j].faults(),
    {
        let ghost prev = self.units@;
        let mut unit = self.units.remove(i);
        let ghost before = unit;
        let fault = unit.take_fault();
        proof {
            assert(before == prev[i as int]);
            assert(prev[i as int].wf());
            assert(unit.hw() == before.hw() && unit.spec_caps() == before.spec_caps());
        }
        self.units.insert(i, unit);
        proof {
            assert(self.units@ =~= prev.update(i as int, unit));
        }
        fault
    }

    /// Takes the first report that the units have, in unit order: a fault that a unit recorded,
    /// whose record it clears, or, once the unit's records are empty, that it dropped faults,
    /// which it clears so that the unit records faults again. One call goes through the units
    /// once, but a device that keeps faulting refills their records: callers bound how many
    /// reports they take at a time.
    pub fn next_fault(&mut self) -> (r: Option<DmaFault>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).units().len() == old(self).units().len(),
            forall|j: int|
                0 <= j < old(self).units().len() ==> #[trigger] final(self).units()[j].spec_caps()
                    == old(self).units()[j].spec_caps(),
            final(self).mapped() == old(self).mapped(),
            final(self).hidden() == old(self).hidden(),
            final(self).stale() == old(self).stale(),
            final(self).drains() == old(self).drains(),
            final(self).spec_root() == old(self).spec_root(),
            final(self).tables_contents() == old(self).tables_contents(),
            final(self).domain_contents() == old(self).domain_contents(),
            final(self).memory() == old(self).memory(),
            old(self).kept_by(final(self)),
            like_units(old(self).units(), final(self).units()),
            old(self).took(final(self), r),
    {
        proof {
            self.domain.lemma_kept_self();
            assert forall|j: int| 0 <= j < self.units@.len() implies {
                &&& #[trigger] self.units@[j].wf()
                &&& self.units@[j].hw().rta == self.tables.spec_root()
                &&& fits(self.units@[j].spec_caps(), self.limit@, self.domain.spec_max_leaf())
            } by {
                assert(old(self).units@[j].wf());
            }
        }
        let mut i: usize = 0;
        while i < self.units.len()
            invariant
                self.tables == old(self).tables,
                self.domain == old(self).domain,
                self.limit == old(self).limit,
                self.stale == old(self).stale,
                self.drains == old(self).drains,
                self.units@.len() == old(self).units@.len(),
                i <= self.units@.len(),
                old(self).wf(),
                old(self).domain.kept_by(&old(self).domain),
                like_units(old(self).units@, self.units@),
                forall|j: int|
                    0 <= j < self.units@.len() ==> #[trigger] self.units@[j].spec_caps() == old(
                        self,
                    ).units@[j].spec_caps(),
                forall|j: int|
                    0 <= j < self.units@.len() ==> #[trigger] self.units@[j].faults() == old(
                        self,
                    ).units@[j].faults(),
                forall|j: int|
                    0 <= j < self.units@.len() ==> {
                        &&& #[trigger] self.units@[j].wf()
                        &&& self.units@[j].hw().rta == self.tables.spec_root()
                        &&& fits(
                            self.units@[j].spec_caps(),
                            self.limit@,
                            self.domain.spec_max_leaf(),
                        )
                    },
            decreases self.units@.len() - i,
        {
            let ghost prev = self.units@;
            let mut unit = self.units.remove(i);
            let ghost before = unit;
            proof {
                assert(before == prev[i as int]);
                assert(prev[i as int].wf());
            }
            let fault = unit.take_fault();
            let lost = if fault.is_none() {
                unit.take_overflow()
            } else {
                false
            };
            proof {
                assert(unit.hw() == before.hw() && unit.spec_caps() == before.spec_caps());
            }
            self.units.insert(i, unit);
            proof {
                assert(self.units@ =~= prev.update(i as int, unit));
                assert forall|j: int| 0 <= j < self.units@.len() implies {
                    &&& #[trigger] self.units@[j].wf()
                    &&& self.units@[j].hw().rta == self.tables.spec_root()
                    &&& fits(self.units@[j].spec_caps(), self.limit@, self.domain.spec_max_leaf())
                } by {
                    assert(prev[j].wf());
                }
                proofs::lemma_like_update(old(self).units@, prev, i as int, unit);
            }
            if let Some(fault) = fault {
                return Some(DmaFault::Recorded { unit: i, fault });
            }
            if lost {
                return Some(DmaFault::Lost { unit: i });
            }
            i += 1;
        }
        None
    }

    /// The number of units.
    pub fn count(&self) -> (n: usize)
        ensures
            n == self.units().len(),
    {
        self.units.len()
    }

    /// Unit `i` sends every request that reaches it where `dma::outcome` says, when it reads the
    /// tables from physical memory `pm` and caches nothing stale.
    pub proof fn lemma_dma(&self, pm: PhysMem, i: int, req: DmaRequest)
        requires
            self.wf(),
            0 <= i < self.units().len(),
            agrees(pm, self.tables_contents()),
            agrees(pm, self.domain_contents()),
        ensures
            dma_outcome(pm, self.units()[i].spec_caps()@, self.spec_root(), req) == outcome(
                self.mapped(),
                width(self.units()[i].spec_caps()@),
                req,
            ),
    {
        let unit = self.units@[i];
        assert(unit.wf());
        crate::dma::lemma_outcome(
            pm,
            unit.spec_caps()@,
            &self.tables,
            self.limit@,
            &self.domain,
            req,
        );
    }
}

/// `post`, a unit after a drain, is `pre` that completed what it had submitted and then a
/// domain-selective IOTLB invalidation of the identity domain, with both drain hints, and a
/// wait.
pub open spec fn drained<B: Bus, M: TableMem>(pre: Unit<B, M>, post: Unit<B, M>) -> bool {
    let n = pre.hw().submitted.len() as int;
    &&& post.wf()
    &&& post.hw().rta == pre.hw().rta
    &&& post.spec_caps() == pre.spec_caps()
    &&& post.hw().submitted.len() == n + 2
    &&& post.hw().submitted.take(n) == pre.hw().submitted
    &&& decode(post.hw().submitted[n]) == Some(
        Desc::Iotlb(IotlbInvalidation::Domain { did: ROOT_DID }, drain_all()),
    )
    &&& decode(post.hw().submitted[n + 1]) matches Some(Desc::Wait { .. })
}

/// `new` has as many units as `old`, each with the same capabilities and root table pointer:
/// what the bounds on the units' caches read of them, and what drains and fault reads keep.
pub open spec fn like_units<B: Bus, M: TableMem>(
    old: Seq<Unit<B, M>>,
    new: Seq<Unit<B, M>>,
) -> bool {
    &&& new.len() == old.len()
    &&& forall|i: int|
        0 <= i < old.len() ==> {
            &&& #[trigger] new[i].spec_caps() == old[i].spec_caps()
            &&& new[i].hw().rta == old[i].hw().rta
        }
}

} // verus!
