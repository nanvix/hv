// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Fault reporting (§7.1.3, §11.4.7.1, §11.4.7.6): hv takes the faults that a unit has recorded,
//! one at a time, and clears each record so that the unit can record the next fault.

use crate::caps::Caps;
use crate::regs::{Bus, PFO, Regs, WINDOW};
use vstd::prelude::*;

#[cfg(verus_only)]
use hv_hwspec::bits::bits;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// FSTS_REG.PPF: a fault-recording register holds a fault.
pub const PPF: u32 = 1 << 1;

/// A fault that a unit recorded: the requester, the page of the address it accessed, whether it
/// read (T1) or wrote, and the fault reason (§7.1.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fault {
    pub source_id: u16,
    pub page: u64,
    pub read: bool,
    pub reason: u8,
}

/// A unit's fault-recording registers: `count` registers of 16 bytes from byte `offset` of its
/// register set.
pub struct Records {
    offset: u64,
    count: u64,
}

impl Records {
    /// The registers lie in the part of the register set that hv maps.
    pub closed spec fn wf(&self) -> bool {
        &&& self.offset % 16 == 0
        &&& 1 <= self.count
        &&& self.offset + 16 * self.count <= WINDOW
    }

    pub closed spec fn spec_offset(&self) -> u64 {
        self.offset
    }

    pub closed spec fn spec_count(&self) -> u64 {
        self.count
    }

    /// These are the fault-recording registers that CAP_REG value `cap` locates
    /// (`spec::record`).
    pub open spec fn of(&self, cap: u64) -> bool {
        &&& self.spec_offset() == (bits(cap, 33, 24) * 16) as u64
        &&& self.spec_count() == (bits(cap, 47, 40) + 1) as u64
    }

    /// The fault-recording registers of a unit with capabilities `caps`, if they lie in the
    /// first page of its register set, which hv maps.
    pub fn new(caps: &Caps) -> (r: Option<Records>)
        ensures
            r matches Some(records) ==> {
                &&& records.wf()
                &&& records.spec_offset() == caps.fro
                &&& records.spec_count() == caps.nfr
            },
    {
        if caps.fro & 0xf == 0 && caps.nfr >= 1 && caps.fro <= WINDOW && caps.nfr <= (WINDOW
            - caps.fro) / 16 {
            proof {
                proofs::lemma_records_fit(caps.fro, caps.nfr);
            }
            Some(Records { offset: caps.fro, count: caps.nfr })
        } else {
            None
        }
    }
}

/// The fault in a fault-recording register, from its low and high halves: FI (bits 63:12), SID
/// (bits 79:64), FR (bits 103:96), and T1 (bit 126).
fn decode(lo: u64, hi: u64) -> (f: Fault)
    ensures
        f == spec::fault_of(lo, hi),
{
    Fault {
        source_id: (hi & 0xffff) as u16,
        page: lo & !0xfffu64,
        read: hi & (1u64 << 62u64) != 0,
        reason: ((hi >> 32u64) & 0xff) as u8,
    }
}

/// Takes a fault that the unit has recorded, if any, and clears its record. The unit fills its
/// fault-recording registers in turn, around, and leaves one that holds a fault alone until hv
/// clears it (§7.2.1). While FSTS_REG.PPF is set, FSTS_REG.FRI names the register that the first
/// pending fault went to when PPF was last set (§11.4.7.1). The scan starts there, or at the first
/// register if FRI names none, and reads the registers once around, until one holds a fault, so
/// polls lose no fault and take none twice. While FRI names one, they take the faults oldest
/// first, unless the unit's filling has come back around to a register that hv cleared after
/// PPF was set: the scan then reaches the newer fault there before older ones.
pub fn take_fault<B: Bus>(regs: &mut Regs<B>, records: &Records) -> (fault: Option<Fault>)
    requires
        records.wf(),
        records.of(old(regs).hw().cap),
    ensures
        final(regs).hw() == old(regs).hw(),
        spec::took(old(regs).faults(), final(regs).faults(), fault),
{
    let status = regs.fault_status();
    if status & PPF == 0 {
        return None;
    }
    let fri = ((status >> 8u32) & 0xff) as u64;
    let first = if fri < records.count {
        fri
    } else {
        0
    };
    let mut i: u64 = 0;
    while i < records.count
        invariant
            records.wf(),
            records.of(regs.hw().cap),
            first < records.count,
            regs.hw() == old(regs).hw(),
            regs.faults() == old(regs).faults(),
        decreases records.count - i,
    {
        let index = if first + i < records.count {
            first + i
        } else {
            first + i - records.count
        };
        proof {
            proofs::lemma_record_fits(records.offset, records.count, index);
        }
        let offset = records.offset + 16 * index;
        let (lo, hi) = regs.fault_record(offset);
        if hi & (1u64 << 63u64) != 0 {
            regs.clear_fault(offset);
            proof {
                assert(regs.faults().taken.last() == (offset, lo, hi));
                assert(old(regs).faults().held.insert(offset, (lo, hi)).remove(offset) =~= old(
                    regs,
                ).faults().held.remove(offset));
            }
            return Some(decode(lo, hi));
        }
        i += 1;
    }
    None
}

/// Whether the unit has dropped faults because its fault-recording registers were full
/// (FSTS_REG.PFO). It clears the report.
pub fn take_overflow<B: Bus>(regs: &mut Regs<B>) -> (lost: bool)
    ensures
        final(regs).hw() == old(regs).hw(),
        final(regs).faults() == old(regs).faults(),
{
    if regs.fault_status() & PFO != 0 {
        regs.clear_overflow();
        true
    } else {
        false
    }
}

} // verus!
