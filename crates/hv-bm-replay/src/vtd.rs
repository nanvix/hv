// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VT-d's bring-up checks, as hv's `vtd::start` makes them, with hv-iommu's code over the record's
//! readings of the units (section 8) and of their invalidation queues (section 10).

use std::cell::Cell;
use std::collections::BTreeMap;
use std::rc::Rc;

use hv_bm_format::bootinfo::{Record, Tag, VtdQueue, VtdUnit};
use hv_iommu::boot::{self, Error, Frames};
use hv_iommu::caps::Caps;
use hv_iommu::dmar::Dmar;
use hv_iommu::domain::Domain;
use hv_iommu::refusal::{self, Queue, Refusal};
use hv_iommu::unit;
use hv_mm::table::{FrameTable, Owner};
use hv_paging::mem::{FrameAlloc, TableMem};

use super::Fail;

/// GSTS_REG.QIES (bit 26): the unit's queued invalidation is on.
const QIES: u32 = 1 << 26;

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

/// The units' check before the takeover (`boot::check`): they fit the identity domain, below
/// frame `bound`, with the largest pages that they all support.
pub(super) fn units(units: &[(Caps, VtdUnit)], dmar: &Dmar, bound: u64) -> Checked {
    let caps = caps(units);
    let max_leaf = boot::largest_pages(&caps);
    let max_phys = bound * 0x1000;
    boot::check(&caps, dmar.haw, max_phys, max_leaf, bound)
        .map_err(|error| refused(Refusal::Start(error)))?;
    Ok(((), None))
}

/// The identity domain's check: hv-iommu builds the domain over the frames below `bound` but
/// hv's, which `table` holds, and the context tables, with frames from the boot pool, `pool`
/// frames, after one for the units' status words and one queue for each. The replay counts the
/// frames with hv-iommu's code. hv's heap, which never frees, shares the pool, and it holds the
/// frame table's codes by then, 2 bytes per frame of the table's span; what else it took, the
/// record doesn't show, so the replay can only tell that VT-d's frames don't fit beside the codes.
pub(super) fn domain_pool(
    units: &[(Caps, VtdUnit)],
    dmar: &Dmar,
    table: &FrameTable,
    bound: u64,
    pool: u64,
) -> Checked {
    let taken = Rc::new(Cell::new(0));
    let alloc = Counted(Rc::clone(&taken));
    let max_leaf = boot::largest_pages(&caps(units));
    let mut domain = Domain::new(Tables::default(), alloc, max_leaf, bound * 0x1000)
        .map_err(|_| Fail::Unknown("hv-iommu's Domain::new ran out of frames".into()))?;
    let keep: Vec<Frames> = (table.runs(Owner::Hv, bound).iter())
        .map(|run| Frames {
            start: run.start,
            end: run.start + run.pages,
        })
        .collect();
    boot::map_identity(&mut domain, &keep, bound)
        .map_err(|error| Fail::Unknown(format!("hv-iommu's map_identity: {error:?}")))?;
    let limit = 1u64.checked_shl(u32::from(dmar.haw) + 1);
    (domain.context_tables(Tables::default(), limit.unwrap_or(u64::MAX)))
        .map_err(|_| Fail::Unknown("hv-iommu's context_tables ran out of frames".into()))?;
    let needed = taken.get() + 1 + dmar.units.len() as u64;
    let codes = table.span() * 2;
    let why = format!(
        "VT-d's status words, queues, and tables take {needed:#x} frames of the boot pool's \
         {pool:#x}, which hv's heap shares, with the frame table's {codes:#x} bytes of codes"
    );
    if needed > pool.saturating_sub(codes.div_ceil(0x1000)) {
        // Which of VT-d's allocations fails first depends on what else the heap took.
        return Err(Fail::Refuse(None, Some(why)));
    }
    Err(Fail::Unknown(why))
}

/// The takeover's check: hv takes the units over from the last to the first, each with
/// `unit::check` on its capabilities, then turns firmware's invalidation queue off if it's on.
/// The record holds the units' state from before ExitBootServices, whose handlers may change it,
/// so a queue that's on leaves the check unknown, with what hv logs if the queue stays on. Whether
/// the units finish hv's commands in time, only the hardware decides.
pub(super) fn takeover(record: &Record<'_>, units: &[(Caps, VtdUnit)]) -> Checked {
    let queues: Vec<VtdQueue> = (record.entries(Tag::VTD_QUEUES))
        .map(|entries| entries.collect())
        .unwrap_or_default();
    for (index, (caps, unit)) in units.iter().enumerate().rev() {
        unit::check(caps).map_err(|error| refused(Refusal::Start(Error::Unit(index, error))))?;
        if unit.gsts & QIES == 0 {
            continue;
        }
        let base = unit.base;
        let on = format!("firmware left unit {index}'s invalidation queue on");
        let Some(queue) = queues.iter().find(|queue| queue.base == base) else {
            return Err(Fail::Unknown(format!("{on}, which the record lacks")));
        };
        let (head, tail) = (queue.iqh, queue.iqt);
        if head != tail {
            let queue = Queue::Unfetched { head, tail };
            let line = Refusal::FirmwareQueue { index, queue };
            return Err(Fail::Unknown(format!(
                "{on}, with descriptors unfetched: if they stay so, hv logs \"{line}\""
            )));
        }
        let at = refusal::last_descriptor(queue.iqa, head);
        return Err(Fail::Unknown(format!(
            "{on}: if the unit doesn't turn it off, hv logs a line on its last descriptor, at \
             {at:#x}"
        )));
    }
    Ok(((), Some("if the units finish hv's commands in time".into())))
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

/// Frames from a pool without end, counted, which hands each frame out once, as hv's boot pool
/// does.
struct Counted(Rc<Cell<u64>>);

impl FrameAlloc for Counted {
    fn alloc(&mut self) -> Option<u64> {
        let taken = self.0.get() + 1;
        self.0.set(taken);
        Some(taken * 0x1000)
    }

    fn release(&mut self, _: u64) {}
}
