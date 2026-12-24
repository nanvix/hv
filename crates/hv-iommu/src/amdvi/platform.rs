// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bringing AMD-Vi up on the whole platform at boot (docs/architecture/boot.md, "AMD-Vi first").
//! hv checks every IOMMU before it writes any register, builds the identity domain over every
//! frame below a bound except hv's and those that it keeps (`identity::keep`), then the device table that
//! the IOMMUs share, which sends every DeviceID there, and then brings every IOMMU up with them.
//! Then `AmdVi` hides, reveals, and drains for the root's identity domain, and reads the IOMMUs'
//! event logs (`AmdVi::next_fault`).

use crate::amdvi::command;
use crate::amdvi::dte::{self, DevTab};
use crate::amdvi::events::{self, Report};
use crate::amdvi::identity;
use crate::amdvi::io_table::AmdIo;
use crate::amdvi::mmio::Bus;
use crate::amdvi::queue;
use crate::amdvi::start::{self, Refusal, Resources, Unit};
use crate::boot::{self, hv_runs, map_identity};
use crate::domain::Domain;
use crate::tables::OutOfMemory;
use alloc::vec::Vec;
use hv_mm::table::FrameTable;
use hv_paging::mem::{FrameAlloc, TableMem};
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::amdvi::command::WHOLE;
#[cfg(verus_only)]
use crate::amdvi::command::spec::{Cmd, decode};
#[cfg(verus_only)]
use crate::amdvi::queue::spec::kept as hw_kept;
#[cfg(verus_only)]
use crate::amdvi::regs;
#[cfg(verus_only)]
use crate::amdvi::regs::spec::page_base;
#[cfg(verus_only)]
use crate::amdvi::unit::SLOTS_LOG;
#[cfg(verus_only)]
use crate::amdvi::unit::spec::holds_queue;
#[cfg(verus_only)]
use crate::boot::kept;
use hv_hwspec::amdvi::AmdViRegs;
#[cfg(verus_only)]
use hv_hwspec::amdvi::cache::AmdViInvalidation;
#[cfg(verus_only)]
use hv_mm::table::Owner;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use proofs::{
    lemma_like_refl, lemma_like_requeued, lemma_like_update, lemma_programmed, lemma_requeued_up,
};
#[cfg(verus_only)]
use spec::{programmed, regs_of};

verus! {

/// Why hv couldn't bring AMD-Vi up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// There is no IOMMU.
    NoIommu,
    /// hv refused the IOMMU at this index of `iommus`, or couldn't bring it up.
    Iommu(usize, Refusal),
    /// The device table's frames, or an IOMMU's command buffer, event log, or completion store,
    /// aren't aligned below 2^52, or a SysMgt value isn't 0 to 3.
    Resources,
    /// The bound lies beyond the frame table or beyond what the domain maps, or the page of all
    /// ones or FD_0000_0000h to FF_FFFF_FFFFh overlaps one of hv's runs.
    Ranges,
    /// The domain's allocator ran out of frames for tables.
    OutOfMemory,
}

/// A drain's request to the IOMMU at this index failed (`queue::invalidate`): its invalidations
/// may not have happened, so hv must stop, naming it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failed {
    pub iommu: usize,
    pub error: queue::Error,
}

/// What the IOMMU at this index reported through its event log (`events::take`): an event that it
/// logged, or that it dropped events.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fault {
    pub iommu: usize,
    pub report: Report,
}

/// Whether IOMMU `u` is up, translating through the device table at `dev_tab` (`start::unit`):
/// its command buffer runs, it walks the identity domain's 4 levels with HTRangeIgnore clear, its
/// exclusion range is off, so is PerfOptEn where it has the register (PerfOptSup), which would let
/// privileged integrated devices bypass it (§3.4.9), the control register's features that hv
/// doesn't use are off, the first commands that hv handed it, INVALIDATE_IOMMU_ALL and a
/// COMPLETION_WAIT, have finished, and hv reads its event log, whose base register names the log's
/// frame, with 2^8 entries.
pub open spec fn up<B: Bus, M: TableMem>(u: Unit<B, M>, dev_tab: u64) -> bool {
    &&& u.queue.wf(u.regs.hw())
    &&& (u.regs.hw().features.hats_levels matches Some(levels) && levels >= start::LEVELS)
    &&& u.regs.hw().features.ia_sup
    &&& !u.regs.hw().features.ht_range_ignore
    &&& u.regs.hw().excl_clear
    &&& (u.regs.hw().features.perf_opt_sup ==> u.regs.hw().perf_opt_clear)
    &&& u.regs.hw().control & regs::CONTROL_ON == regs::CONTROL_ON
    &&& u.regs.hw().control & regs::CONTROL_OFF == 0
    &&& u.regs.hw().dev_tab == Some(regs::spec::dev_tab(dev_tab))
    &&& u.regs.hw().submitted.len() >= 2
    &&& decode(u.regs.hw().submitted[0]) == Some(Cmd::Inv(AmdViInvalidation::All))
    &&& decode(u.regs.hw().submitted[1]) matches Some(Cmd::Wait { .. })
    &&& u.regs.hw().finished.contains(1)
    &&& u.log.wf()
    &&& u.regs.hw().evt_log matches Some(r) && regs::spec::log_len(r) == SLOTS_LOG
        && regs::spec::log_base_of(r) == u.log.spec_addr()
}

/// Whether `res` is what `start::unit` takes: hv hasn't handed the IOMMU a command, its memory
/// holds its command buffer's frame, that frame, its event log's, and its completion store are
/// aligned below 2^52, and hv reads its event log from an entry of it.
pub open spec fn takes<B: Bus, M: TableMem>(res: Resources<B, M>) -> bool {
    &&& res.regs.hw().submitted.len() == 0
    &&& holds_queue(&res.mem, res.frame)
    &&& page_base(res.frame)
    &&& page_base(res.log.spec_addr())
    &&& res.log.wf()
    &&& res.store.spec_addr() & 7 == 0
    &&& res.store.spec_addr() < 0x10_0000_0000_0000
}

/// Whether IOMMU `post` is `pre` with more commands handed to it, some of which it may have
/// finished (`queue::spec::kept`), its command buffer still in order, and its event log as it was.
pub open spec fn requeued<B: Bus, M: TableMem>(pre: Unit<B, M>, post: Unit<B, M>) -> bool {
    &&& hw_kept(pre.regs.hw(), post.regs.hw())
    &&& post.queue.wf(post.regs.hw())
    &&& post.log == pre.log
}

/// Whether IOMMU `post` is `pre` drained (`AmdVi::drain`): hv handed it INVALIDATE_IOMMU_PAGES
/// for all of the identity domain, with S and PDE set, then a COMPLETION_WAIT, which has finished,
/// so that it no longer caches what the domain no longer maps (hwspec's `lemma_whole_domain`), and
/// the rest of it is as it was (`queue::spec::kept`), its event log too.
pub open spec fn drained<B: Bus, M: TableMem>(pre: Unit<B, M>, post: Unit<B, M>) -> bool {
    let n = pre.regs.hw().submitted.len() as int;
    &&& hw_kept(pre.regs.hw(), post.regs.hw())
    &&& post.queue.wf(post.regs.hw())
    &&& post.log == pre.log
    &&& post.regs.hw().submitted.len() == n + 2
    &&& decode(post.regs.hw().submitted[n]) == Some(
        Cmd::Inv(
            AmdViInvalidation::Pages {
                domain: dte::DOMAIN as u64,
                addr: WHOLE,
                s: true,
                pde: true,
            },
        ),
    )
    &&& decode(post.regs.hw().submitted[n + 1]) matches Some(Cmd::Wait { .. })
    &&& post.regs.hw().finished.contains(n + 1)
}

/// `new` has as many IOMMUs as `old`, each with the state that its caches' bounds read as it was:
/// requests only add commands, and finish some (`queue::spec::kept`). Drains, even failed ones,
/// keep it.
pub open spec fn like_units<B: Bus, M: TableMem>(
    old: Seq<Unit<B, M>>,
    new: Seq<Unit<B, M>>,
) -> bool {
    &&& new.len() == old.len()
    &&& forall|i: int| 0 <= i < old.len() ==> hw_kept(#[trigger] old[i].regs.hw(), new[i].regs.hw())
}

/// hv's AMD-Vi: every IOMMU, each translating through the device table that they share, which
/// sends every DeviceID to the root identity domain, with its SysMgt value, the bound that the
/// domain was built with, and what hv-hwspec's `amdvi` reads of each IOMMU's registers.
pub struct AmdVi<B: Bus, M: TableMem, A: FrameAlloc> {
    // Nothing reads the domain and the device table yet: AmdVi holds them, so that nothing else
    // writes their memory while the IOMMUs read it.
    #[allow(dead_code)]
    domain: Domain<AmdIo, M, A>,
    #[allow(dead_code)]
    dev_tab: DevTab<M>,
    units: Vec<Unit<B, M>>,
    bound: u64,
    // Only ghost code reads these, and plain builds erase them.
    #[allow(dead_code)]
    sysmgt: Ghost<Seq<u8>>,
    #[allow(dead_code)]
    stale: Ghost<Set<nat>>,
    #[allow(dead_code)]
    drains: Ghost<nat>,
    #[allow(dead_code)]
    hw: Ghost<Seq<AmdViRegs>>,
}

impl<B: Bus, M: TableMem, A: FrameAlloc> AmdVi<B, M, A> {
    /// The domain is well formed. The device table sends every DeviceID to it, with a SysMgt value
    /// of 0 to 3, from frames that the domain's allocator handed out for something other than its
    /// tables, so that the domain never takes them. Every IOMMU is up, translating through it, and
    /// its registers are what hv programmed in them (`regs_of`).
    pub closed spec fn wf(&self) -> bool {
        &&& self.domain.wf()
        &&& self.sysmgt@.len() == dte::ENTRIES
        &&& forall|d: int| 0 <= d < dte::ENTRIES ==> #[trigger] self.sysmgt@[d] <= 3
        &&& self.dev_tab.holds(self.domain.spec_root(), self.sysmgt@)
        &&& forall|k: int|
            0 <= k < dte::FRAMES ==> #[trigger] self.domain.others().contains(
                dte::spec::frame(self.dev_tab.spec_base(), k),
            )
        &&& forall|i: int|
            0 <= i < self.units@.len() ==> #[trigger] up(self.units@[i], self.dev_tab.spec_base())
        &&& self.stale@ <= self.domain.hidden()
        &&& self.hw@.len() == self.units@.len()
        &&& forall|i: int|
            0 <= i < self.units@.len() ==> #[trigger] regs_of(self.units@[i], self.hw@[i])
    }

    /// The frames that the root's devices may reach, each at itself.
    pub closed spec fn mapped(&self) -> Set<nat> {
        self.domain.mapped()
    }

    /// The frames that deposits hid from the domain.
    pub closed spec fn hidden(&self) -> Set<nat> {
        self.domain.hidden()
    }

    /// The IOMMUs, in the order of `start`'s `iommus`.
    pub closed spec fn units(&self) -> Seq<Unit<B, M>> {
        self.units@
    }

    /// The base of the device table.
    pub closed spec fn dev_tab_base(&self) -> u64 {
        self.dev_tab.spec_base()
    }

    /// The memory of every table that the IOMMUs walk: the device table, and the domain's tables,
    /// whose frames differ, the domain's allocator having handed the device table's out for
    /// something else (`wf`).
    pub closed spec fn memory(&self) -> Map<u64, Seq<u64>> {
        self.dev_tab.contents().union_prefer_right(self.domain.contents())
    }

    /// How many writes to the domain's tables took this AMD-Vi's to `new`'s.
    pub closed spec fn writes(&self, new: &Self) -> nat {
        self.domain.writes(&new.domain)
    }

    /// The memory of every table that the IOMMUs walk after the first `j` writes that took this
    /// AMD-Vi's tables to `new`'s: the domain's tables as those writes left them, and the device
    /// table, which hides and reveals keep (`lemma_written_ends`).
    pub closed spec fn memory_after(&self, new: &Self, j: nat) -> Map<u64, Seq<u64>> {
        self.domain.after(&new.domain, j).union_prefer_right(self.dev_tab.contents())
    }

    /// The hidden frames whose translations the IOMMUs may still cache: those hidden since the
    /// last drain.
    pub closed spec fn stale(&self) -> Set<nat> {
        self.stale@
    }

    /// How many drains have succeeded since `start`: each one emptied the stale frames.
    pub closed spec fn drains(&self) -> nat {
        self.drains@
    }

    /// The first frame past those that the domain mapped when `start` built it.
    pub closed spec fn spec_bound(&self) -> u64 {
        self.bound
    }

    /// What hv-hwspec's `amdvi` reads of each IOMMU's registers, in the order of `units`, for the
    /// IOMMUs' life: what hv programmed in them, as `wf` pins it (`regs_of`), and what hv neither
    /// programs nor reads back, HtAtsResv and whether the IOMMU takes the MSI window as memory, as
    /// `start`'s argument gave it.
    pub closed spec fn hw(&self) -> Seq<AmdViRegs> {
        self.hw@
    }

    /// `new` is this AMD-Vi after hides, reveals, drains, and fault reads: as many IOMMUs, each
    /// with what its caches' bounds read as it was (`like_units`), and with the same registers
    /// (`hw`), the same device table, SysMgt values, and bound, and a domain that keeps every entry
    /// of this domain's tables that references a table.
    pub closed spec fn kept_by(&self, new: &Self) -> bool {
        &&& like_units(self.units@, new.units@)
        &&& new.hw == self.hw
        &&& new.dev_tab == self.dev_tab
        &&& new.sysmgt == self.sysmgt
        &&& new.bound == self.bound
        &&& self.domain.kept_by(&new.domain)
    }

    /// `new` is this AMD-Vi after `next_fault` returned `r`: if IOMMU `iommu` logged an event, it's
    /// the one in the entry at the head of that IOMMU's log, which joins the entries that hv took,
    /// and past which hv moved the head (`Log::took`), and hv wrote that head, once, to the IOMMU's
    /// head pointer register, which hands it the entry back; the other IOMMUs' logs and head pointer
    /// registers, and every IOMMU's if hv took no event, are as they were.
    pub open spec fn took(&self, new: &Self, r: Option<Fault>) -> bool {
        &&& new.units().len() == self.units().len()
        &&& match r {
            Some(Fault { iommu, report: Report::Logged(e) }) => {
                &&& iommu < self.units().len()
                &&& self.units()[iommu as int].log.took(new.units()[iommu as int].log, Some(e))
                &&& new.units()[iommu as int].regs.evt_heads()
                    == self.units()[iommu as int].regs.evt_heads().push(
                    new.units()[iommu as int].log.spec_head(),
                )
                &&& forall|j: int|
                    0 <= j < self.units().len() && j != iommu ==> {
                        &&& #[trigger] new.units()[j].log == self.units()[j].log
                        &&& new.units()[j].regs.evt_heads() == self.units()[j].regs.evt_heads()
                    }
            },
            _ => forall|j: int|
                0 <= j < self.units().len() ==> {
                    &&& #[trigger] new.units()[j].log == self.units()[j].log
                    &&& new.units()[j].regs.evt_heads() == self.units()[j].regs.evt_heads()
                },
        }
    }

    /// How many IOMMUs there are.
    pub fn count(&self) -> (n: usize)
        ensures
            n == self.units().len(),
    {
        self.units.len()
    }

    /// The first frame past those that the domain mapped when `start` built it, which the root's
    /// identity domain takes as its bound.
    pub fn bound(&self) -> (bound: u64)
        ensures
            bound == self.spec_bound(),
    {
        self.bound
    }

    /// Hides frame `frame`, which the domain maps, from the root's devices. The IOMMUs may still
    /// cache its translation until the next drain. Its leaf is left absent, which hv writes as
    /// zero, Next Level 0 and IR and IW clear: an IOMMU may cache it as the entry at which a walk
    /// faulted (§2.1.3), which grants nothing and leads no walk further (hwspec's `pde_harmless`),
    /// even once a reveal has replaced it (`lemma_cache_kept`). If it runs out of tables, nothing
    /// changes. Either way, `written` accounts for each of its writes to the domain's tables.
    pub fn hide(&mut self, frame: u64) -> (r: Result<(), OutOfMemory>)
        requires
            old(self).wf(),
            old(self).mapped().contains(frame as nat),
        ensures
            final(self).wf(),
            old(self).kept_by(final(self)),
            final(self).units() == old(self).units(),
            final(self).hw() == old(self).hw(),
            final(self).dev_tab_base() == old(self).dev_tab_base(),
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
        proof {
            lemma_like_refl(self.units@);
        }
        r
    }

    /// Reveals frame `frame`, which the domain hid, to the root's devices again, without memory or
    /// an invalidation. An IOMMU may have cached a walk that faulted on the frame while it was
    /// hidden (§2.1.3; hwspec's `walk_faults_at`, `pde_faults`, and `faulting_translation`), and a
    /// faulting walk only denies access, so the frame leaves the stale ones and isolation holds.
    /// A device's DMA to the frame may keep faulting until the next drain, though, so the call
    /// that reveals it, a withdrawal or a deposit that undoes its hide, drains once before it
    /// returns (hv-partition's `Iommu::REVEAL_DRAINS`). `written` accounts for its one write to the
    /// domain's tables.
    pub fn reveal(&mut self, frame: u64)
        requires
            old(self).wf(),
            old(self).hidden().contains(frame as nat),
        ensures
            final(self).wf(),
            old(self).kept_by(final(self)),
            final(self).units() == old(self).units(),
            final(self).hw() == old(self).hw(),
            final(self).dev_tab_base() == old(self).dev_tab_base(),
            final(self).mapped() == old(self).mapped().insert(frame as nat),
            final(self).hidden() == old(self).hidden().remove(frame as nat),
            final(self).stale() == old(self).stale().remove(frame as nat),
            final(self).drains() == old(self).drains(),
            old(self).written(final(self)),
    {
        self.domain.reveal(frame);
        self.stale = Ghost(self.stale@.remove(frame as nat));
        proof {
            lemma_like_refl(self.units@);
        }
    }

    /// Has every IOMMU invalidate the identity domain's translations and waits until each has
    /// (docs/architecture/boot.md, "At run time"): INVALIDATE_IOMMU_PAGES for all of
    /// `dte::DOMAIN`, with S and PDE set, since a hide may have split a large page, then a
    /// COMPLETION_WAIT, which also drains the DMA that relied on what the invalidation covered
    /// (§2.4.1, §2.4.3). Then no IOMMU caches a hidden frame's translation, and one more drain has
    /// succeeded. The device table never changes after `start`, so a drain needs no
    /// INVALIDATE_DEVTAB_ENTRY. A failed request may not have invalidated, so hv must stop, naming
    /// the IOMMU (`Failed`). Either way, it keeps the tables' memory, the domain, the device table,
    /// and what the IOMMUs' caches' bounds read of the IOMMUs, every one of them.
    pub fn drain(&mut self) -> (r: Result<(), Failed>)
        requires
            old(self).wf(),
        ensures
            final(self).mapped() == old(self).mapped(),
            final(self).hidden() == old(self).hidden(),
            final(self).memory() == old(self).memory(),
            final(self).dev_tab_base() == old(self).dev_tab_base(),
            final(self).units().len() == old(self).units().len(),
            final(self).hw() == old(self).hw(),
            old(self).kept_by(final(self)),
            final(self).drains() == if r is Ok {
                old(self).drains() + 1
            } else {
                old(self).drains()
            },
            r is Ok ==> {
                &&& final(self).wf()
                &&& final(self).stale() == Set::<nat>::empty()
                &&& forall|i: int|
                    0 <= i < final(self).units().len() ==> drained(
                        old(self).units()[i],
                        #[trigger] final(self).units()[i],
                    )
            },
            r matches Err(failed) ==> {
                &&& final(self).stale() == old(self).stale()
                &&& failed.iommu < old(self).units().len()
            },
    {
        proof {
            self.domain.lemma_kept_self();
        }
        let cmds = [command::domain_pages(dte::DOMAIN)];
        let mut i: usize = 0;
        while i < self.units.len()
            invariant
                self.domain == old(self).domain,
                self.dev_tab == old(self).dev_tab,
                self.sysmgt == old(self).sysmgt,
                self.stale == old(self).stale,
                self.drains == old(self).drains,
                self.hw == old(self).hw,
                self.units@.len() == old(self).units@.len(),
                i <= self.units@.len(),
                old(self).wf(),
                old(self).domain.kept_by(&old(self).domain),
                cmds@.len() == 1,
                decode(cmds@[0]) == Some(
                    Cmd::Inv(
                        AmdViInvalidation::Pages {
                            domain: dte::DOMAIN as u64,
                            addr: WHOLE,
                            s: true,
                            pde: true,
                        },
                    ),
                ),
                forall|j: int|
                    0 <= j < i ==> drained(old(self).units@[j], #[trigger] self.units@[j]),
                forall|j: int|
                    i <= j < self.units@.len() ==> #[trigger] self.units@[j] == old(self).units@[j],
            decreases self.units@.len() - i,
        {
            let ghost prev = self.units@;
            let mut unit = self.units.remove(i);
            proof {
                assert(unit == prev[i as int]);
                assert(up(prev[i as int], self.dev_tab.spec_base()));
            }
            // SAFETY: `start::unit` started the IOMMU's queue with these registers, its own.
            let r = unsafe { queue::invalidate(&mut unit.regs, &mut unit.queue, &cmds) };
            self.units.insert(i, unit);
            proof {
                assert(self.units@ =~= prev.update(i as int, unit));
            }
            if let Err(error) = r {
                proof {
                    lemma_like_requeued(old(self).units@, prev, i as int);
                    lemma_like_update(old(self).units@, prev, i as int, unit);
                }
                return Err(Failed { iommu: i, error });
            }
            proof {
                let pre = prev[i as int].regs.hw();
                let post = self.units@[i as int].regs.hw();
                let n = pre.submitted.len() as int;
                assert(post.submitted.take(n + 1)[n] == post.submitted[n]);
                assert((pre.submitted + cmds@)[n] == cmds@[0]);
                assert(post.submitted.last() == post.submitted[n + 1]);
                assert(old(self).units@[i as int] == prev[i as int]);
            }
            i += 1;
        }
        proof {
            lemma_like_requeued(old(self).units@, self.units@, self.units@.len() as int);
            assert forall|j: int| 0 <= j < self.units@.len() implies #[trigger] up(
                self.units@[j],
                self.dev_tab.spec_base(),
            ) by {
                lemma_requeued_up(old(self).units@[j], self.units@[j], self.dev_tab.spec_base());
            }
            // A drain changes only what `regs_of` doesn't read of each IOMMU.
            assert forall|j: int| 0 <= j < self.units@.len() implies #[trigger] regs_of(
                self.units@[j],
                self.hw@[j],
            ) by {
                assert(regs_of(old(self).units@[j], self.hw@[j]));
                assert(drained(old(self).units@[j], self.units@[j]));
            }
        }
        self.stale = Ghost(Set::empty());
        self.drains = Ghost(self.drains@ + 1);
        Ok(())
    }

    /// Takes the first report that the IOMMUs' event logs have, in IOMMU order (`events::take`):
    /// an event that an IOMMU logged, past which hv moves its head pointer, or, once hv has read
    /// every entry of an IOMMU's log, that the log overflowed, after which hv restarts it. One call
    /// goes through the IOMMUs once, but a device that keeps faulting refills their logs: callers
    /// bound how many reports they take at a time. It changes none of what the isolation rests on:
    /// the domain, the device table, the registers that hv-hwspec reads, and what the IOMMUs'
    /// caches' bounds read of them.
    pub fn next_fault(&mut self) -> (r: Option<Fault>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).mapped() == old(self).mapped(),
            final(self).hidden() == old(self).hidden(),
            final(self).stale() == old(self).stale(),
            final(self).drains() == old(self).drains(),
            final(self).memory() == old(self).memory(),
            final(self).dev_tab_base() == old(self).dev_tab_base(),
            final(self).units().len() == old(self).units().len(),
            final(self).hw() == old(self).hw(),
            old(self).kept_by(final(self)),
            r matches Some(f) ==> f.iommu < old(self).units().len(),
            old(self).took(final(self), r),
    {
        let mut found: Option<Fault> = None;
        let mut i: usize = 0;
        while i < self.units.len() && found.is_none()
            invariant
                self.domain == old(self).domain,
                self.dev_tab == old(self).dev_tab,
                self.sysmgt == old(self).sysmgt,
                self.stale == old(self).stale,
                self.drains == old(self).drains,
                self.hw == old(self).hw,
                self.units@.len() == old(self).units@.len(),
                i <= self.units@.len(),
                old(self).wf(),
                found matches Some(f) ==> f.iommu < i,
                old(self).took(&*self, found),
                forall|j: int|
                    #![trigger self.units@[j]]
                    0 <= j < self.units@.len() ==> {
                        &&& self.units@[j].regs.hw() == old(self).units@[j].regs.hw()
                        &&& up(self.units@[j], self.dev_tab.spec_base())
                    },
            decreases self.units@.len() - i,
        {
            let ghost prev = self.units@;
            proof {
                let c = prev[i as int].regs.hw().control;
                assert(c & 0x1407u64 == 0x1407u64 ==> c & 1u64 != 0 && c & 4u64 != 0)
                    by (bit_vector);
            }
            // In place: a poll moves no other IOMMU's state.
            let unit = &mut self.units[i];
            let r = events::take(&mut unit.regs, &mut unit.log);
            proof {
                assert(self.units@ =~= prev.update(i as int, self.units@[i as int]));
            }
            if let Some(report) = r {
                found = Some(Fault { iommu: i, report });
            }
            i += 1;
        }
        proof {
            self.domain.lemma_kept_self();
            lemma_like_refl(old(self).units@);
            assert forall|j: int| 0 <= j < self.units@.len() implies #[trigger] regs_of(
                self.units@[j],
                self.hw@[j],
            ) by {
                assert(regs_of(old(self).units@[j], self.hw@[j]));
            }
            assert forall|j: int| 0 <= j < old(self).units@.len() implies hw_kept(
                #[trigger] old(self).units@[j].regs.hw(),
                self.units@[j].regs.hw(),
            ) by {
                assert(self.units@[j].regs.hw() == old(self).units@[j].regs.hw());
            }
        }
        found
    }
}

#[cfg(any(test, feature = "test-dma"))]
impl<B: Bus, M: TableMem, A: FrameAlloc> AmdVi<B, M, A> {
    /// Test only (`test-dma`, and hv-iommu's own tests): has every IOMMU invalidate the device
    /// table entry of DeviceID `device`, with INVALIDATE_DEVTAB_ENTRY and then a COMPLETION_WAIT
    /// (§2.4.2), and waits until each has. On hardware, hv needs none: its device table never
    /// changes after `start`, whose INVALIDATE_IOMMU_ALL covered every entry. QEMU's AMD IOMMU,
    /// though, translates an emulated device's DMA only once the device's entry has been
    /// invalidated (`dma-remap`, docs/testing.md). A failed request names the IOMMU. Either way, it
    /// keeps the tables, the domain, the device table, and what the IOMMUs' caches' bounds read of
    /// them.
    pub fn invalidate_entry(&mut self, device: u16) -> (r: Result<(), Failed>)
        requires
            old(self).wf(),
        ensures
            final(self).mapped() == old(self).mapped(),
            final(self).hidden() == old(self).hidden(),
            final(self).stale() == old(self).stale(),
            final(self).drains() == old(self).drains(),
            final(self).memory() == old(self).memory(),
            final(self).dev_tab_base() == old(self).dev_tab_base(),
            final(self).units().len() == old(self).units().len(),
            final(self).hw() == old(self).hw(),
            old(self).kept_by(final(self)),
            r is Ok ==> final(self).wf(),
            r matches Err(failed) ==> failed.iommu < old(self).units().len(),
    {
        proof {
            self.domain.lemma_kept_self();
        }
        let cmds = [command::devtab(device)];
        let mut i: usize = 0;
        while i < self.units.len()
            invariant
                self.domain == old(self).domain,
                self.dev_tab == old(self).dev_tab,
                self.sysmgt == old(self).sysmgt,
                self.stale == old(self).stale,
                self.drains == old(self).drains,
                self.hw == old(self).hw,
                self.units@.len() == old(self).units@.len(),
                i <= self.units@.len(),
                old(self).wf(),
                old(self).domain.kept_by(&old(self).domain),
                cmds@.len() == 1,
                decode(cmds@[0]) == Some(Cmd::Inv(AmdViInvalidation::DevTab { device_id: device })),
                forall|j: int|
                    0 <= j < i ==> requeued(old(self).units@[j], #[trigger] self.units@[j]),
                forall|j: int|
                    i <= j < self.units@.len() ==> #[trigger] self.units@[j] == old(self).units@[j],
            decreases self.units@.len() - i,
        {
            let ghost prev = self.units@;
            let mut unit = self.units.remove(i);
            proof {
                assert(unit == prev[i as int]);
                assert(up(prev[i as int], self.dev_tab.spec_base()));
            }
            // SAFETY: `start::unit` started the IOMMU's queue with these registers, its own.
            let r = unsafe { queue::invalidate(&mut unit.regs, &mut unit.queue, &cmds) };
            self.units.insert(i, unit);
            proof {
                assert(self.units@ =~= prev.update(i as int, unit));
            }
            if let Err(error) = r {
                proof {
                    lemma_like_requeued(old(self).units@, prev, i as int);
                    lemma_like_update(old(self).units@, prev, i as int, unit);
                }
                return Err(Failed { iommu: i, error });
            }
            proof {
                assert(old(self).units@[i as int] == prev[i as int]);
            }
            i += 1;
        }
        proof {
            lemma_like_requeued(old(self).units@, self.units@, self.units@.len() as int);
            assert forall|j: int| 0 <= j < self.units@.len() implies #[trigger] up(
                self.units@[j],
                self.dev_tab.spec_base(),
            ) by {
                lemma_requeued_up(old(self).units@[j], self.units@[j], self.dev_tab.spec_base());
            }
            assert forall|j: int| 0 <= j < self.units@.len() implies #[trigger] regs_of(
                self.units@[j],
                self.hw@[j],
            ) by {
                assert(regs_of(old(self).units@[j], self.hw@[j]));
                assert(requeued(old(self).units@[j], self.units@[j]));
            }
        }
        Ok(())
    }
}

/// Brings AMD-Vi up on the IOMMUs that `iommus` give. It checks every IOMMU first, as
/// `start::check` does, and its resources, so that it brings none up if it refuses one. Then it
/// maps, in the empty `domain`, every frame below `bound` but those that `identity::keep` keeps,
/// each to itself: those that the frame table `table` gives hv (`boot::hv_runs`), the page of all
/// ones `ones`, if any, and FD_0000_0000h to FF_FFFF_FFFFh; `AmdVi` keeps `bound`. It writes the
/// device table in the `dte::FRAMES` frames from `dev_base` on, which `dev_mem` adopts, with
/// SysMgt `sysmgt[d]` for each DeviceID `d`, and brings every IOMMU up through it, in order
/// (`start::unit`).
///
/// The table's `Hv` frames are hv's memory, and the MMIO that hv keeps from the root, each
/// IOMMU's register window and each hidden function's ECAM page among it. A device's DMA into an
/// IOMMU's registers would undo the isolation, so the domain mustn't map them, as VT-d's unit
/// registers are hv's frames too.
///
/// `regs`, a ghost argument, gives each IOMMU, by its index in `iommus`, what hv-hwspec's `amdvi`
/// reads of it that hv neither programs nor reads back: HtAtsResv and whether the IOMMU takes the
/// MSI window as memory. AMD-Vi keeps them with what hv programs (`hw`), so what hv proves of AMD-Vi
/// holds whatever they are, the hardware's values among them.
///
/// # Safety
///
/// As `start::unit`'s for each IOMMU, with the device table at `dev_base`. Each IOMMU's command
/// buffer, event log, and completion store are its own, in hv's frames outside the domain's tables
/// and the device table, so that neither hv's writes to them nor the IOMMUs' reach the tables that
/// the IOMMUs read. Those tables keep their frames for as long as an IOMMU may read them, even if
/// AMD-Vi doesn't come up or the `AmdVi` is dropped: the domain's allocator doesn't hand such a
/// frame out again.
#[allow(
    clippy::too_many_arguments,
    reason = "the IOMMUs, the domain, the device table's memory, base, and SysMgt values, the frame \
              table, and the registers that hv doesn't program"
)]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub unsafe fn start<B: Bus, M: TableMem, A: FrameAlloc>(
    iommus: Vec<Resources<B, M>>,
    domain: Domain<AmdIo, M, A>,
    dev_mem: M,
    dev_base: u64,
    sysmgt: &[u8],
    table: &FrameTable,
    ones: Option<u64>,
    bound: u64,
    regs: Ghost<Seq<AmdViRegs>>,
) -> (r: Result<AmdVi<B, M, A>, Error>)
    requires
        table.wf(),
        domain.wf(),
        domain.mapped() == Set::<nat>::empty(),
        domain.hidden() == Set::<nat>::empty(),
        forall|k: int|
            0 <= k < dte::FRAMES ==> #[trigger] domain.others().contains(
                dte::spec::frame(dev_base, k),
            ),
        dev_mem.inv(),
        dev_mem.contents().dom() == Set::<u64>::empty(),
        forall|i: int|
            #![trigger iommus@[i]]
            0 <= i < iommus@.len() ==> {
                &&& iommus@[i].regs.hw().submitted.len() == 0
                &&& holds_queue(&iommus@[i].mem, iommus@[i].frame)
                &&& iommus@[i].log.wf()
            },
    ensures
        r matches Ok(amdvi) ==> {
            &&& amdvi.wf()
            &&& amdvi.units().len() == iommus@.len()
            &&& amdvi.hidden() == Set::<nat>::empty()
            &&& amdvi.stale() == Set::<nat>::empty()
            &&& amdvi.drains() == 0
            &&& amdvi.dev_tab_base() == dev_base
            &&& amdvi.spec_bound() == bound
            &&& forall|f: nat| #[trigger]
                amdvi.mapped().contains(f) <==> {
                    &&& f < bound
                    &&& table@[f] != Owner::Hv@
                    &&& !identity::spec::ht(f)
                    &&& !identity::spec::is_ones(ones, f)
                }
            &&& forall|i: int|
                #![trigger amdvi.hw()[i]]
                0 <= i < iommus@.len() ==> {
                    &&& amdvi.hw()[i].ht_ats_resv == regs@[i].ht_ats_resv
                    &&& amdvi.hw()[i].msi_as_memory == regs@[i].msi_as_memory
                }
        },
{
    let n = iommus.len();
    if n == 0 {
        return Err(Error::NoIommu);
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == iommus.len(),
            i <= n,
            forall|j: int|
                #![trigger iommus@[j]]
                0 <= j < n ==> {
                    &&& iommus@[j].regs.hw().submitted.len() == 0
                    &&& holds_queue(&iommus@[j].mem, iommus@[j].frame)
                    &&& iommus@[j].log.wf()
                },
            forall|j: int| 0 <= j < i ==> #[trigger] takes(iommus@[j]),
        decreases n - i,
    {
        let res = &iommus[i];
        match start::check(&res.regs, res.window, res.hat_dis, res.viommu) {
            Ok(()) => {},
            Err(refusal) => return Err(Error::Iommu(i, refusal)),
        }
        if !page(res.frame) || !page(res.log.addr()) || res.store.addr() & 7 != 0
            || res.store.addr() >= 0x10_0000_0000_0000 {
            return Err(Error::Resources);
        }
        i += 1;
    }
    if !page(dev_base) || dev_base > 0x10_0000_0000_0000 - dte::FRAMES * 0x1000 || sysmgt.len()
        != dte::ENTRIES as usize {
        return Err(Error::Resources);
    }
    let mut d: usize = 0;
    while d < sysmgt.len()
        invariant
            d <= sysmgt.len(),
            forall|e: int| 0 <= e < d ==> #[trigger] sysmgt[e] <= 3,
        decreases sysmgt.len() - d,
    {
        if sysmgt[d] > 3 {
            return Err(Error::Resources);
        }
        d += 1;
    }
    if bound > table.frames() {
        return Err(Error::Ranges);
    }
    let hv = hv_runs(table, bound);
    let keep = match identity::keep(hv.as_slice(), ones, bound) {
        Some(keep) => keep,
        None => return Err(Error::Ranges),
    };
    let mut domain = domain;
    match map_identity(&mut domain, keep.as_slice(), bound) {
        Ok(()) => {},
        Err(boot::Error::OutOfMemory) => return Err(Error::OutOfMemory),
        Err(_) => return Err(Error::Ranges),
    }
    let root = domain.root();
    proof {
        domain.lemma_root();
    }
    let dev_tab = dte::build(dev_mem, dev_base, root, sysmgt);
    let mut amdvi = AmdVi {
        domain,
        dev_tab,
        units: Vec::new(),
        bound,
        sysmgt: Ghost(sysmgt@),
        stale: Ghost(Set::empty()),
        drains: Ghost(0),
        hw: Ghost(Seq::empty()),
    };
    proof {
        assert forall|f: nat| #[trigger]
            amdvi.domain.mapped().contains(f) <==> {
                &&& f < bound
                &&& table@[f] != Owner::Hv@
                &&& !identity::spec::ht(f)
                &&& !identity::spec::is_ones(ones, f)
            } by {
            assert(amdvi.domain.mapped().contains(f) <==> f < bound && !kept(keep@, f));
        }
    }
    let mut iommus = iommus;
    let ghost all = iommus@;
    let mut i: usize = 0;
    while i < n
        invariant
            amdvi.wf(),
            amdvi.units@.len() == i,
            amdvi.domain.hidden() == Set::<nat>::empty(),
            amdvi.stale@ == Set::<nat>::empty(),
            amdvi.drains@ == 0,
            amdvi.dev_tab.spec_base() == dev_base,
            amdvi.bound == bound,
            forall|f: nat| #[trigger]
                amdvi.domain.mapped().contains(f) <==> {
                    &&& f < bound
                    &&& table@[f] != Owner::Hv@
                    &&& !identity::spec::ht(f)
                    &&& !identity::spec::is_ones(ones, f)
                },
            page_base(dev_base),
            n == all.len(),
            i <= n,
            iommus@ == all.subrange(i as int, n as int),
            forall|j: int| 0 <= j < n ==> #[trigger] takes(all[j]),
            forall|j: int|
                #![trigger amdvi.hw@[j]]
                0 <= j < i ==> {
                    &&& amdvi.hw@[j].ht_ats_resv == regs@[j].ht_ats_resv
                    &&& amdvi.hw@[j].msi_as_memory == regs@[j].msi_as_memory
                },
        decreases n - i,
    {
        let res = iommus.remove(0);
        proof {
            assert(res == all[i as int]);
            assert(takes(all[i as int]));
            assert(iommus@ =~= all.subrange(i + 1, n as int));
        }
        // SAFETY: the caller vouches for each IOMMU's resources and for the device table, as
        // `start::unit` asks.
        let u = match unsafe { start::unit(res, dev_base) } {
            Ok(u) => u,
            Err(refusal) => return Err(Error::Iommu(i, refusal)),
        };
        let ghost before = amdvi.units@;
        let ghost hw_before = amdvi.hw@;
        let ghost unit_regs = programmed(u, regs@[i as int]);
        amdvi.units.push(u);
        amdvi.hw = Ghost(amdvi.hw@.push(unit_regs));
        proof {
            regs::spec::lemma_log_base(all[i as int].log.spec_addr(), SLOTS_LOG);
            lemma_programmed(amdvi.units@[i as int], dev_base, regs@[i as int]);
            assert forall|j: int| 0 <= j < amdvi.units@.len() implies #[trigger] up(
                amdvi.units@[j],
                amdvi.dev_tab.spec_base(),
            ) by {
                if j < i {
                    assert(amdvi.units@[j] == before[j]);
                }
            }
            assert forall|j: int| 0 <= j < amdvi.units@.len() implies #[trigger] regs_of(
                amdvi.units@[j],
                amdvi.hw@[j],
            ) by {
                if j < i {
                    assert(amdvi.units@[j] == before[j]);
                    assert(amdvi.hw@[j] == hw_before[j]);
                }
            }
            assert forall|j: int| #![trigger amdvi.hw@[j]] 0 <= j < i + 1 implies {
                &&& amdvi.hw@[j].ht_ats_resv == regs@[j].ht_ats_resv
                &&& amdvi.hw@[j].msi_as_memory == regs@[j].msi_as_memory
            } by {
                if j < i {
                    assert(amdvi.hw@[j] == hw_before[j]);
                }
            }
        }
        i += 1;
    }
    proof {
        assert(amdvi.mapped() == amdvi.domain.mapped());
    }
    Ok(amdvi)
}

/// Whether `base` is aligned below 2^52.
fn page(base: u64) -> (ok: bool)
    ensures
        ok == page_base(base),
{
    base & 0xfff == 0 && base < 0x10_0000_0000_0000
}

} // verus!
