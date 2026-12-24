// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Where a unit's fault-recording registers lie, and what taking a fault from them does.

use super::Fault;
use crate::regs::Faults;
use hv_hwspec::bits::bits;
use vstd::prelude::*;

verus! {

/// Byte `offset` of a unit's register set starts one of the fault-recording registers that its
/// CAP_REG value `cap` locates: NFR + 1 registers of 16 bytes from byte FRO × 16 (§11.4.2).
pub open spec fn record(cap: u64, offset: u64) -> bool {
    let first = (bits(cap, 33, 24) * 16) as u64;
    let count = (bits(cap, 47, 40) + 1) as u64;
    &&& first <= offset < first + 16 * count
    &&& (offset - first) % 16 == 0
}

/// The fault in a fault-recording register whose low and high halves are `lo` and `hi`: FI (bits
/// 63:12), SID (bits 79:64), FR (bits 103:96), and T1 (bit 126) (§11.4.7.6).
pub open spec fn fault_of(lo: u64, hi: u64) -> Fault {
    Fault {
        source_id: (hi & 0xffff) as u16,
        page: lo & !0xfffu64,
        read: hi & (1u64 << 62u64) != 0,
        reason: ((hi >> 32u64) & 0xff) as u8,
    }
}

/// `new` is what hv has read of a unit's faults, `old`, after it took `fault`: if it took one, it
/// cleared one record that it held, and no other, and `fault` is the one that the record held,
/// as hv held it if it held it before; if it took none, it cleared none, and holds what it held.
pub open spec fn took(old: Faults, new: Faults, fault: Option<Fault>) -> bool {
    match fault {
        Some(f) => {
            let (offset, lo, hi) = new.taken.last();
            &&& new.taken == old.taken.push((offset, lo, hi))
            &&& old.held.contains_key(offset) ==> old.held[offset] == (lo, hi)
            &&& new.held == old.held.remove(offset)
            &&& f == fault_of(lo, hi)
        },
        None => new == old,
    }
}

} // verus!
