// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A remapping unit that hv has taken over: its registers, capabilities, invalidation queue, and
//! fault-recording registers. hv drives a unit only through this type, which pairs the queue
//! with its unit, so the queue's contracts hold by construction.
//!
//! Taking a unit over keeps translation as firmware left it, and never turns it off: hv points
//! the unit at its own root table while it translates, if it does, and turns it on only after
//! that (docs/architecture/boot.md).

use crate::caps::{Caps, Unsupported};
use crate::command::{self, POLLS, Timeout};
use crate::descriptor::{self, Descriptor};
use crate::fault::{self, Fault, Records};
use crate::qi::{self, Queue};
use crate::regs::{Bus, EPM, IRE, PRS, QIE, Regs, SLOTS, Status};
use hv_paging::mem::TableMem;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::caps::spec::{spec_caps, supported};
#[cfg(verus_only)]
use crate::descriptor::spec::{Desc, decode};
#[cfg(verus_only)]
use crate::fault::spec::took;
#[cfg(verus_only)]
use crate::regs::spec::*;
#[cfg(verus_only)]
use crate::regs::{Faults, Hw};

#[cfg(test)]
mod tests;

verus! {

/// Why hv couldn't take a unit over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The host address width isn't 12 to 52 bits, or the queue, its status word, or the root
    /// table lies at or above 2^HAW, where the unit can't reach it.
    AddressWidth,
    /// The unit lacks what hv requires.
    Unsupported(Unsupported),
    /// The unit's fault-recording registers lie beyond the page of registers that hv maps.
    FaultRecords,
    /// The unit didn't finish a command in time.
    Timeout,
    /// Firmware's invalidation queue stays on: the unit hasn't fetched every descriptor in time,
    /// or it keeps the queue on anyway, as QEMU's does unless the last descriptor that it fetched
    /// was a wait. `iqa` is IQA_REG, and `head` and `tail` are IQH_REG and IQT_REG, which locate
    /// that descriptor.
    FirmwareQueue { iqa: u64, head: u64, tail: u64 },
}

/// The checks of a unit's capabilities `caps` that `Unit::start` makes before it changes the
/// unit's state, in its order: what hv requires of every unit (`Caps::check`), then
/// fault-recording registers in the page of registers that hv maps, which it returns. Tools make
/// them on capabilities read elsewhere, such as a record of the unit's registers.
pub fn check(caps: &Caps) -> (r: Result<Records, Error>)
    ensures
        r matches Ok(records) ==> {
            &&& supported(*caps)
            &&& records.wf()
            &&& records.spec_offset() == caps.fro
            &&& records.spec_count() == caps.nfr
        },
{
    if let Err(e) = caps.check() {
        return Err(Error::Unsupported(e));
    }
    match Records::new(caps) {
        Some(records) => Ok(records),
        None => Err(Error::FaultRecords),
    }
}

/// A unit that translates with hv's root table and invalidates through hv's queue.
pub struct Unit<B: Bus, M: TableMem> {
    regs: Regs<B>,
    caps: Caps,
    queue: Queue<M>,
    records: Records,
}

impl<B: Bus, M: TableMem> Unit<B, M> {
    /// The unit is idle and translating, has the capabilities that its registers report, on a
    /// platform of its host address width, which are what hv requires, and its queue is ready.
    pub closed spec fn wf(&self) -> bool {
        &&& idle(self.regs.hw())
        &&& self.regs.hw().te
        &&& self.regs.hw().haw == self.caps.haw
        &&& self.caps == spec_caps(
            (self.caps.haw - 1) as u8,
            self.regs.hw().ver,
            self.regs.hw().cap,
            self.regs.hw().ecap,
        )
        &&& supported(self.caps)
        &&& self.queue.wf(self.regs.hw())
        &&& self.records.wf()
        &&& self.records.of(self.regs.hw().cap)
    }

    /// The unit's state.
    pub closed spec fn hw(&self) -> Hw {
        self.regs.hw()
    }

    /// What hv has read of the unit's faults.
    pub closed spec fn faults(&self) -> Faults {
        self.regs.faults()
    }

    pub closed spec fn spec_caps(&self) -> Caps {
        self.caps
    }

    /// The unit has what hv requires.
    pub proof fn lemma_supported(&self)
        requires
            self.wf(),
        ensures
            supported(self.spec_caps()),
    {
    }

    /// Takes over the unit whose registers `bus` reaches, on a platform whose DMAR reports
    /// `haw_field` (the host address width minus one), and makes it translate with the root table
    /// at `rta`. It checks that the unit can reach the root table, `frame`, and `status`, below
    /// 2^HAW. It waits for a write of PMEN_REG that firmware may have left pending, masks the
    /// unit's fault events and drops the faults that it recorded, turns interrupt remapping off and
    /// firmware's queue off, starts hv's queue in `frame` of `mem` with waits that write `status`,
    /// points the unit at `rta`, invalidates its context-cache and IOTLB globally, turns
    /// translation on, and then turns off the protected memory regions that firmware may have
    /// enabled.
    ///
    /// # Safety
    ///
    /// `Status::new` set `status` up for the waits of this unit's queue alone, and hv uses its
    /// word for nothing else, even once it drops the unit. The unit reads what `mem` holds: it
    /// snoops, or `mem` flushes its writes from the CPU caches, as `VtdMem` does with `flush`.
    /// Dropping `mem` frees no frame that the unit may still fetch, as it may after a `Timeout`:
    /// `VtdMem` frees none. `rta` is the root table of complete translation tables that the unit
    /// reads as hv wrote them, and their frames hold those tables for as long as the unit may
    /// walk them: `start` may point a unit that translates at them before it fails, and the unit
    /// keeps walking them after the `Unit` is dropped.
    pub unsafe fn start(bus: B, haw_field: u8, mem: M, frame: u64, status: Status, rta: u64) -> (r:
        Result<Self, Error>)
        requires
            frame & 0xfff == 0,
            holds_queue(&mem, frame),
            status.spec_addr() & 3 == 0,
            rta & 0xfff == 0,
        ensures
            r matches Ok(unit) ==> {
                &&& unit.wf()
                &&& unit.hw().rta == rta
                &&& !unit.hw().ire
                &&& unit.spec_caps().plmr || unit.spec_caps().phmr ==> !unit.hw().prs
            },
    {
        if haw_field < 11 {
            return Err(Error::AddressWidth);
        }
        if haw_field > 51 {
            return Err(Error::AddressWidth);
        }
        let haw = haw_field as u64 + 1;
        if frame >> haw != 0 || status.addr() >> haw != 0 || rta >> haw != 0 {
            return Err(Error::AddressWidth);
        }
        let mut regs = Regs::new(bus, haw);
        let caps = Caps::new(haw_field, regs.ver(), regs.cap(), regs.ecap());
        let records = check(&caps)?;
        // hv's first command waits for a write of PMEN_REG that firmware left pending (§6.9).
        if !wait_pmr(&mut regs) {
            return Err(Error::Timeout);
        }
        regs.mask_fault_events();
        drop_faults(&mut regs, &records);
        if regs.status() & IRE != 0 {
            regs.clear_ire();
            if !wait_ire_off(&mut regs) {
                return Err(Error::Timeout);
            }
        }
        if regs.status() & QIE != 0 {
            if !wait_fetched(&regs) {
                return Err(firmware_queue(&regs));
            }
            regs.clear_qie();
            if !wait_qie_off(&mut regs) {
                return Err(firmware_queue(&regs));
            }
        }
        // SAFETY: the caller vouches that `Status::new` set the word up for this unit's queue
        // alone, which submits through `regs` only, and that hv uses it for nothing else; that
        // the unit reads what `mem` holds; and that dropping `mem` frees nothing it may fetch.

        let mut queue = match unsafe { qi::enable(&mut regs, mem, frame, status) } {
            Ok(queue) => queue,
            Err(Timeout) => return Err(Error::Timeout),
        };
        let ghost before = regs.hw();
        if command::set_root_table(&mut regs, rta).is_err() {
            return Err(Error::Timeout);
        }
        proof {
            queue.lemma_kept(before, regs.hw());
        }
        let descs = [descriptor::context_global(), descriptor::iotlb_global()];
        // SAFETY: `enable` turned the queue on with these registers.
        if unsafe { qi::invalidate(&mut regs, &mut queue, &descs) }.is_err() {
            return Err(Error::Timeout);
        }
        let ghost before = regs.hw();
        if command::enable_translation(&mut regs).is_err() {
            return Err(Error::Timeout);
        }
        proof {
            queue.lemma_kept(before, regs.hw());
        }
        // Protected memory regions that firmware enabled go off once hv's tables protect memory.
        let ghost before = regs.hw();
        if caps.plmr || caps.phmr {
            regs.disable_pmr();
            if !wait_pmr(&mut regs) {
                return Err(Error::Timeout);
            }
        }
        proof {
            queue.lemma_kept(before, regs.hw());
        }
        Ok(Unit { regs, caps, queue, records })
    }

    pub fn caps(&self) -> (caps: Caps)
        ensures
            caps == self.spec_caps(),
    {
        self.caps
    }

    /// Submits the invalidations `descs`, then a wait, and waits until the unit has completed
    /// them all. Callers that Verus doesn't check get the same guarantees: `Timeout` also reports,
    /// before any slot is written, more than `SLOTS - 2` descriptors, one that isn't an
    /// invalidation, and a queue that an earlier `Timeout` may have left with descriptors pending
    /// (`qi::invalidate`).
    pub fn invalidate(&mut self, descs: &[Descriptor]) -> (r: Result<(), Timeout>)
        requires
            old(self).wf(),
            descs.len() < SLOTS - 1,
            forall|i: int| 0 <= i < descs.len() ==> qi::spec::invalidation(#[trigger] descs[i]),
        ensures
            final(self).hw().rta == old(self).hw().rta,
            final(self).spec_caps() == old(self).spec_caps(),
            r is Ok ==> {
                &&& final(self).wf()
                &&& final(self).hw().submitted.len() == old(self).hw().submitted.len() + descs.len()
                    + 1
                &&& final(self).hw().submitted.take(old(self).hw().submitted.len() + descs.len())
                    == old(self).hw().submitted + descs@
                &&& decode(
                    final(self).hw().submitted[old(self).hw().submitted.len() + descs.len()],
                ) matches Some(Desc::Wait { .. })
            },
    {
        if descs.len() as u64 >= SLOTS - 1 || !invalidations(descs) {
            return Err(Timeout);
        }
        // SAFETY: `start` turned the queue on with these registers, which the unit keeps with it.

        unsafe { qi::invalidate(&mut self.regs, &mut self.queue, descs) }
    }

    /// Takes a fault that the unit has recorded, if any, and clears its record.
    pub fn take_fault(&mut self) -> (fault: Option<Fault>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).hw() == old(self).hw(),
            final(self).spec_caps() == old(self).spec_caps(),
            took(old(self).faults(), final(self).faults(), fault),
    {
        fault::take_fault(&mut self.regs, &self.records)
    }

    /// Whether the unit dropped faults because its records were full, which it then forgets.
    pub fn take_overflow(&mut self) -> (lost: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).hw() == old(self).hw(),
            final(self).spec_caps() == old(self).spec_caps(),
            final(self).faults() == old(self).faults(),
    {
        fault::take_overflow(&mut self.regs)
    }
}

/// Drops the faults that the unit recorded before hv took it over: QEMU's unit records no new
/// fault while one is pending.
fn drop_faults<B: Bus>(regs: &mut Regs<B>, records: &Records)
    requires
        records.wf(),
        records.of(old(regs).hw().cap),
    ensures
        final(regs).hw() == old(regs).hw(),
{
    let mut more = true;
    let mut n: u64 = 0;
    while more && n < 256
        invariant
            records.wf(),
            records.of(regs.hw().cap),
            regs.hw() == old(regs).hw(),
        decreases 256 - n,
    {
        more = fault::take_fault(regs, records).is_some();
        n += 1;
    }
    fault::take_overflow(regs);
}

/// Waits until GSTS_REG.IRES has followed IRE, which is clear.
fn wait_ire_off<B: Bus>(regs: &mut Regs<B>) -> (done: bool)
    requires
        !old(regs).hw().srtp,
        old(regs).hw().te == old(regs).hw().tes,
        old(regs).hw().qie == old(regs).hw().qies,
        old(regs).hw().epm == old(regs).hw().prs,
        !old(regs).hw().ire,
    ensures
        kept(old(regs).hw(), final(regs).hw()),
        final(regs).hw().te == old(regs).hw().te,
        done ==> idle(final(regs).hw()),
{
    let mut polls = 0;
    while polls < POLLS
        invariant
            !regs.hw().srtp,
            regs.hw().te == regs.hw().tes,
            regs.hw().qie == regs.hw().qies,
            regs.hw().epm == regs.hw().prs,
            !regs.hw().ire,
            regs.hw().te == old(regs).hw().te,
            kept(old(regs).hw(), regs.hw()),
        decreases POLLS - polls,
    {
        if regs.status() & IRE == 0 {
            return true;
        }
        polls += 1;
    }
    false
}

/// Whether every descriptor of `descs` invalidates the context-cache or the IOTLB.
fn invalidations(descs: &[Descriptor]) -> (b: bool)
    ensures
        b == forall|i: int| 0 <= i < descs.len() ==> qi::spec::invalidation(#[trigger] descs[i]),
{
    let mut i: usize = 0;
    while i < descs.len()
        invariant
            i <= descs.len(),
            forall|j: int| 0 <= j < i ==> qi::spec::invalidation(#[trigger] descs[j]),
        decreases descs.len() - i,
    {
        if !is_invalidation(descs[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether descriptor `d` invalidates the context-cache or the IOTLB, as the model decodes it.
fn is_invalidation(d: Descriptor) -> (b: bool)
    ensures
        b == qi::spec::invalidation(d),
{
    d.hi == 0 && (d.lo == 0x11 || d.lo & !0xc0u64 == 0x12 || d.lo & !0xffff_00c0u64 == 0x22)
}

/// Firmware's queue, which stays on, as its registers locate it.
fn firmware_queue<B: Bus>(regs: &Regs<B>) -> Error {
    let (head, tail) = regs.queue_ends();
    Error::FirmwareQueue { iqa: regs.queue_address(), head, tail }
}

/// Waits until the unit has fetched every descriptor in firmware's queue.
fn wait_fetched<B: Bus>(regs: &Regs<B>) -> bool {
    let mut polls = 0;
    while polls < POLLS
        decreases POLLS - polls,
    {
        let (head, tail) = regs.queue_ends();
        if head == tail {
            return true;
        }
        polls += 1;
    }
    false
}

/// Waits until PMEN_REG.PRS has followed EPM: until the unit's protected memory regions, if it has
/// any, are on or off as last asked.
fn wait_pmr<B: Bus>(regs: &mut Regs<B>) -> (done: bool)
    requires
        gcmd_idle(old(regs).hw()),
    ensures
        kept(old(regs).hw(), final(regs).hw()),
        final(regs).hw().te == old(regs).hw().te,
        final(regs).hw().rta == old(regs).hw().rta,
        final(regs).hw().epm == old(regs).hw().epm,
        done ==> idle(final(regs).hw()),
{
    let mut polls = 0;
    while polls < POLLS
        invariant
            gcmd_idle(regs.hw()),
            kept(old(regs).hw(), regs.hw()),
            regs.hw().te == old(regs).hw().te,
            regs.hw().rta == old(regs).hw().rta,
            regs.hw().epm == old(regs).hw().epm,
        decreases POLLS - polls,
    {
        let pmen = regs.pmr_status();
        if (pmen & EPM != 0) == (pmen & PRS != 0) {
            return true;
        }
        polls += 1;
    }
    false
}

/// Waits until GSTS_REG.QIES has followed QIE, which is clear.
fn wait_qie_off<B: Bus>(regs: &mut Regs<B>) -> (done: bool)
    requires
        !old(regs).hw().srtp,
        old(regs).hw().te == old(regs).hw().tes,
        old(regs).hw().ire == old(regs).hw().ires,
        old(regs).hw().epm == old(regs).hw().prs,
        !old(regs).hw().qie,
    ensures
        kept(old(regs).hw(), final(regs).hw()),
        final(regs).hw().te == old(regs).hw().te,
        done ==> idle(final(regs).hw()),
{
    let mut polls = 0;
    while polls < POLLS
        invariant
            !regs.hw().srtp,
            regs.hw().te == regs.hw().tes,
            regs.hw().ire == regs.hw().ires,
            regs.hw().epm == regs.hw().prs,
            !regs.hw().qie,
            regs.hw().te == old(regs).hw().te,
            kept(old(regs).hw(), regs.hw()),
        decreases POLLS - polls,
    {
        if regs.status() & QIE == 0 {
            return true;
        }
        polls += 1;
    }
    false
}

} // verus!
