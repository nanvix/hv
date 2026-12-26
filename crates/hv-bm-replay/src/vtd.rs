// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VT-d's bring-up checks, as hv's `vtd::start` makes them, with hv-iommu's code over the record's
//! readings of the units (section 8) and of their invalidation queues (section 10).

use std::cell::Cell;
use std::collections::BTreeMap;
use std::rc::Rc;

use hv_bm_format::bootinfo::{Record, Tag, VtdQueue, VtdUnit};
use hv_boot::info;
use hv_iommu::boot::{self, Error, Frames};
use hv_iommu::caps::Caps;
use hv_iommu::dmar::Dmar;
use hv_iommu::domain::Domain;
use hv_iommu::refusal::{self, Queue, Refusal};
use hv_iommu::unit;
use hv_mm::table::build::LOW_FRAMES;
use hv_mm::table::iommu::DOMAIN_BITS;
use hv_mm::table::{FrameTable, Owner};
use hv_paging::mem::{FrameAlloc, TableMem};

use super::Fail;

#[cfg(test)]
mod tests;

/// GSTS_REG.QIES (bit 26): the unit's queued invalidation is on.
const QIES: u32 = 1 << 26;

/// PMEN_REG.EPM (bit 31), which enables the unit's protected memory regions, and PRS (bit 0), which
/// follows it.
const EPM: u32 = 1 << 31;
const PRS: u32 = 1;

/// The most frames of tables, 256 MiB of them, that the replay builds on its host for the identity
/// domain, which a record could otherwise make far larger.
const BUDGET: u64 = 0x1_0000;

/// A check's outcome, with what it found.
type Checked = Result<((), Option<String>), Fail>;

/// The pool-reach check: the units reach the boot pool, which ends at frame `pool_end`.
pub(super) fn pool_reach(dmar: &Dmar, pool_end: u64) -> Checked {
    refusal::check_pool_reach(dmar.haw, pool_end).map_err(refused)?;
    Ok(((), None))
}

/// The CLFLUSH check, on CPUID.01H:EDX `edx`.
pub(super) fn clflush(edx: u32) -> Checked {
    refusal::check_clflush(edx).map_err(refused)?;
    Ok(((), None))
}

/// Each unit's capabilities, in the DMAR's order, from the units' registers that the record
/// holds, and the registers.
pub(super) fn read(record: &Record<'_>, dmar: &Dmar) -> Result<Vec<(Caps, VtdUnit)>, Fail> {
    let units: Vec<VtdUnit> = (record.entries(Tag::VTD))
        .map(|entries| entries.collect())
        .unwrap_or_default();
    (dmar.units.iter())
        .map(|drhd| {
            let unit = units
                .iter()
                .find(|unit| unit.base == drhd.base)
                .ok_or_else(|| {
                    let base = drhd.base;
                    Fail::Unknown(format!(
                        "the record lacks the registers of the unit at {base:#x}"
                    ))
                })?;
            Ok((Caps::new(dmar.haw, unit.ver, unit.cap, unit.ecap), *unit))
        })
        .collect()
}

/// The units' capabilities.
fn caps(units: &[(Caps, VtdUnit)]) -> Vec<Caps> {
    units.iter().map(|(caps, _)| *caps).collect()
}

/// What VT-d's bring-up can get of hv's boot pool. hv's heap, which never frees, shares the pool,
/// and by then it holds the frame table's codes, 2 bytes per frame of the table's span; what else
/// it took, the record doesn't show.
#[derive(Clone, Copy)]
pub(super) struct Pool {
    /// The pool's first frame.
    start: u64,
    /// The most frames that VT-d can get: the pool's, but those that the codes take.
    spare: u64,
}

impl Pool {
    /// What VT-d can get of the boot pool `frames`, beside `table`'s codes.
    pub(super) fn new(frames: info::Frames, table: &FrameTable) -> Self {
        let codes = (table.span() * 2).div_ceil(0x1000);
        Self {
            start: frames.start,
            spare: (frames.end - frames.start).saturating_sub(codes),
        }
    }
}

/// The frames that hv's glue takes from the boot pool before `boot::check`: one for the units'
/// status words, one queue for each unit, and the identity domain's root.
fn first(dmar: &Dmar) -> u64 {
    2 + dmar.units.len() as u64
}

/// The units' check before the takeover (`boot::check`), on their capabilities if the record
/// gave them (`units`): they fit the identity domain, below frame `bound`, with the largest pages
/// that they all support. hv runs it only once the boot pool, `pool`, spared the glue's first
/// frames, whatever the units' registers.
pub(super) fn units(
    units: Result<&[(Caps, VtdUnit)], Fail>,
    dmar: &Dmar,
    bound: u64,
    pool: Pool,
) -> Checked {
    let (first, spare) = (first(dmar), pool.spare);
    if spare < first {
        return Err(Fail::Unknown(format!(
            "hv stops before it: the boot pool can spare at most {spare:#x} frames beside the \
             frame table's codes, short of the {first:#x} for VT-d's status words, queues, and \
             identity domain's root"
        )));
    }
    let caps = caps(units?);
    let max_leaf = boot::largest_pages(&caps);
    let max_phys = bound * 0x1000;
    boot::check(&caps, dmar.haw, max_phys, max_leaf, bound)
        .map_err(|error| refused(Refusal::Start(error)))?;
    Ok(((), None))
}

/// The units' check before the takeover where the record can't place the domain's bound, against
/// the least bound that hv's frame table allows: the first 4 GiB, which the table always covers,
/// or less where the units' DMA is narrower. A refusal there is hv's, since a wider bound only
/// refuses more. Where a unit doesn't fit, though, an earlier unit's guest width may fall short of
/// the real bound first, unless it covers the widest bound, and hv's line is then `GuestWidth`.
pub(super) fn unbound(units: Result<&[(Caps, VtdUnit)], Fail>, dmar: &Dmar) -> Checked {
    let caps = caps(units?);
    let max_leaf = boot::largest_pages(&caps);
    let widest = (u64::from(dmar.haw) + 1).min(DOMAIN_BITS);
    let least = if widest < 12 {
        1
    } else {
        (1u64 << (widest - 12)).min(LOW_FRAMES)
    };
    let check = |caps: &[Caps]| boot::check(caps, dmar.haw, least * 0x1000, max_leaf, least);
    let Err(error) = check(&caps) else {
        return Ok(((), None));
    };
    let first = (1..caps.len())
        .find(|&n| check(&caps[..n]).is_err())
        .unwrap_or(caps.len());
    if error == Error::Unfit && caps[..first.saturating_sub(1)].iter().any(narrow) {
        let line = Refusal::Start(error);
        return Err(Fail::Refuse(
            None,
            Some(format!(
                "a unit doesn't fit the identity domain: hv logs \"{line}\" unless an earlier \
                 unit's guest width falls short of the domain's bound first"
            )),
        ));
    }
    Err(refused(Refusal::Start(error)))
}

/// Whether the unit's guest width, `caps`', may fall short of a bound that the record can't
/// place: it covers less than the units' DMA width, the widest bound.
fn narrow(caps: &Caps) -> bool {
    caps.mgaw.min(DOMAIN_BITS) < caps.haw.min(DOMAIN_BITS)
}

/// The identity domain's check: hv-iommu builds the domain over the frames below `bound` but
/// hv's, which `table` holds, and the context tables, with frames from the boot pool, `pool`,
/// after one for the units' status words and one queue for each. The replay builds them with
/// hv-iommu's code from the frames that VT-d can get at most, on the units' capabilities if the
/// record gave them (`units`). If they run out, hv refuses, though which of VT-d's allocations
/// fails first depends on what else the heap took; if they don't, the record can't tell. The
/// replay builds at most [`BUDGET`] frames of tables, so a domain larger than that is unknown
/// too, unless the pool runs out first.
pub(super) fn domain_pool(
    units: Result<&[(Caps, VtdUnit)], Fail>,
    dmar: &Dmar,
    table: &FrameTable,
    bound: u64,
    pool: Pool,
) -> Checked {
    within(units, dmar, table, bound, pool, BUDGET)
}

/// `domain_pool`'s check, where the replay builds at most `budget` frames of tables on its host:
/// past that, it can't tell.
fn within(
    units: Result<&[(Caps, VtdUnit)], Fail>,
    dmar: &Dmar,
    table: &FrameTable,
    bound: u64,
    pool: Pool,
    budget: u64,
) -> Checked {
    let spare = pool.spare;
    let short = || {
        Fail::Refuse(
            None,
            Some(format!(
                "VT-d needs more than the {spare:#x} frames that the boot pool can spare beside \
                 the frame table's codes"
            )),
        )
    };
    // The glue's first frames, the status words', the queues, and the domain's root, don't
    // depend on the units' registers.
    if spare < first(dmar) {
        return Err(short());
    }
    let units = units?;
    // The glue takes the status words' frame and the queues first.
    let start = pool.start + first(dmar) - 1;
    let end = (pool.start + spare).min(start + budget);
    // The tables ran out of the pool's frames, or of the replay's budget, which leaves it unsure.
    let ran_out = || {
        if end < pool.start + spare {
            Fail::Unknown(format!(
                "the identity domain's tables take more than the replay's host budget of \
                 {budget:#x} frames"
            ))
        } else {
            short()
        }
    };
    let next = Rc::new(Cell::new(start));
    let alloc = Counted {
        next: Rc::clone(&next),
        end,
    };
    let max_leaf = boot::largest_pages(&caps(units));
    let mut domain =
        Domain::new(Tables::default(), alloc, max_leaf, bound * 0x1000).map_err(|_| ran_out())?;
    let keep: Vec<Frames> = (table.runs(Owner::Hv, bound).iter())
        .map(|run| Frames {
            start: run.start,
            end: run.start + run.pages,
        })
        .collect();
    boot::map_identity(&mut domain, &keep, bound).map_err(|error| match error {
        Error::OutOfMemory => ran_out(),
        error => Fail::Unknown(format!("hv-iommu's map_identity: {error:?}")),
    })?;
    let limit = 1u64.checked_shl(u32::from(dmar.haw) + 1);
    (domain.context_tables(Tables::default(), limit.unwrap_or(u64::MAX))).map_err(|_| ran_out())?;
    let needed = next.get() - pool.start;
    Err(Fail::Unknown(format!(
        "VT-d's status words, queues, and tables take {needed:#x} of the {spare:#x} frames that \
         the boot pool can spare at most beside the frame table's codes"
    )))
}

/// The takeover's check: hv takes the units over from the last to the first, each with
/// `unit::check` on its capabilities, then waits for a change of the unit's protected memory
/// regions that firmware left pending, and turns firmware's invalidation queue off if it's on.
/// The record holds the units' state from before ExitBootServices, whose handlers may change it,
/// so a pending change or a queue that's on leaves the check unknown, with what hv logs if it
/// stays so, unless a unit that hv checks after it fails: hv then refuses either way. Where the
/// record can't place the domain's bound (`placed`), a narrow unit may stop hv at `vtd-units`
/// first. Whether the units finish hv's commands in time, only the hardware decides.
pub(super) fn takeover(record: &Record<'_>, units: &[(Caps, VtdUnit)], placed: bool) -> Checked {
    let queues: Vec<VtdQueue> = (record.entries(Tag::VTD_QUEUES))
        .map(|entries| entries.collect())
        .unwrap_or_default();
    let unsure = !placed && units.iter().any(|(caps, _)| narrow(caps));
    let first = if unsure {
        ", unless a unit's guest width falls short of the domain's bound, which the record can't \
         place, at vtd-units first"
    } else {
        ""
    };
    // What hv finds of the first unit whose state only the hardware settles, if any: a pending
    // change of its protected memory regions, or firmware's queue, which is on.
    let mut on = None;
    for (index, (caps, unit)) in units.iter().enumerate().rev() {
        if let Err(error) = unit::check(caps) {
            let line = Refusal::Start(Error::Unit(index, error)).to_string();
            return Err(match on {
                None if !unsure => Fail::Refuse(Some(line), None),
                None => Fail::Refuse(None, Some(format!("hv logs \"{line}\"{first}"))),
                Some(why) => Fail::Refuse(
                    None,
                    Some(format!("{why}; at the latest, hv logs \"{line}\"{first}")),
                ),
            });
        }
        if on.is_none() && (unit.pmen & EPM != 0) != (unit.pmen & PRS != 0) {
            let line = Refusal::Start(Error::Unit(index, unit::Error::Timeout));
            on = Some(format!(
                "firmware left a change of unit {index}'s protected memory regions pending: if it \
                 stays so, hv logs \"{line}\""
            ));
        }
        if on.is_none() && unit.gsts & QIES != 0 {
            on = Some(queue(&queues, index, unit.base));
        }
    }
    match on {
        Some(why) => Err(Fail::Unknown(why)),
        None => Ok(((), Some("if the units finish hv's commands in time".into()))),
    }
}

/// What hv finds of unit `index`'s invalidation queue, which firmware left on, from the reading
/// in `queues` of the unit at `base`.
fn queue(queues: &[VtdQueue], index: usize, base: u64) -> String {
    let on = format!("firmware left unit {index}'s invalidation queue on");
    let Some(queue) = queues.iter().find(|queue| queue.base == base) else {
        return format!("{on}, which the record lacks");
    };
    let (head, tail) = (queue.iqh, queue.iqt);
    if head != tail {
        let queue = Queue::Unfetched { head, tail };
        let line = Refusal::FirmwareQueue { index, queue };
        return format!("{on}, with descriptors unfetched: if they stay so, hv logs \"{line}\"");
    }
    let at = refusal::last_descriptor(queue.iqa, head);
    format!(
        "{on}: if the unit doesn't turn it off, hv logs a line on its last descriptor, at {at:#x}"
    )
}

/// hv's refusal, with its line.
fn refused(refusal: Refusal) -> Fail {
    Fail::Refuse(Some(refusal.to_string()), None)
}

/// Table frames on the host, for hv-iommu's code: each frame's 512 entries.
#[derive(Default)]
struct Tables(BTreeMap<u64, Box<[u64; 512]>>);

impl TableMem for Tables {
    fn read(&self, frame: u64, index: u64) -> u64 {
        self.0[&frame][index as usize]
    }

    fn write(&mut self, frame: u64, index: u64, entry: u64) {
        self.0.get_mut(&frame).unwrap()[index as usize] = entry;
    }

    fn adopt(&mut self, frame: u64) {
        self.0.insert(frame, Box::new([0; 512]));
    }

    fn forget(&mut self, frame: u64) {
        self.0.remove(&frame);
    }
}

/// The boot pool's frames from `next` up to `end`, which it hands out once each, as hv's boot pool
/// does, and moves `next` past.
struct Counted {
    next: Rc<Cell<u64>>,
    end: u64,
}

impl FrameAlloc for Counted {
    fn alloc(&mut self) -> Option<u64> {
        let frame = self.next.get();
        if frame >= self.end {
            return None;
        }
        self.next.set(frame + 1);
        Some(frame * 0x1000)
    }

    fn release(&mut self, _: u64) {}
}
