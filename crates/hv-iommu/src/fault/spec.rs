// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Where a unit's fault-recording registers lie.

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

} // verus!
