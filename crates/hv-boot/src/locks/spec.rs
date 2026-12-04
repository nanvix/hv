// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the platform's locks mean: the configuration address of a host-bridge register, and when
//! a register's value closes its lock.

use vstd::prelude::*;

use super::Lock;

verus! {

/// The CONFIG_ADDRESS value that reads the doubleword at `offset` of the host bridge's
/// configuration space.
pub open spec fn config_address(offset: u8) -> u32 {
    0x8000_0000u32 | (offset as u32 & 0xfc)
}

/// Whether `value`, `lock`'s register, closes `lock`. A register that hv couldn't read (`None`)
/// leaves its lock open.
pub open spec fn closed(lock: Lock, value: Option<u64>) -> bool {
    match value {
        Some(value) => value & lock.all == lock.all && (lock.any == 0 || value & lock.any != 0),
        None => false,
    }
}

/// Whether `values`, each register of `locks` in order, close every one of them.
pub open spec fn all_closed(locks: Seq<Lock>, values: Seq<Option<u64>>) -> bool {
    &&& locks.len() == values.len()
    &&& forall|i: int| #![trigger locks[i]] 0 <= i < locks.len() ==> closed(locks[i], values[i])
}

} // verus!
