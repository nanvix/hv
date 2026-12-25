// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the platform's locks mean: the configuration address of a host-bridge register, when a
//! register's value closes its lock, and the range that SMRR protects; and when a processor has a
//! feature with which it writes memory by itself, and has it on.

use vstd::prelude::*;

use super::table::BASE_BITS;
use super::writers::Writer;
use super::{Lock, SMRR_MASK, SMRR_VALID};

verus! {

/// The CONFIG_ADDRESS value that reads the doubleword at `offset` of the configuration space of
/// `function`, on bus 0.
pub open spec fn config_address(function: u8, offset: u8) -> u32 {
    0x8000_0000u32 | (function as u32) << 8 | (offset as u32 & 0xfc)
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

/// The size of the range that SMRR's mask, from IA32_SMRR_PHYSMASK `mask`, selects, if its bits
/// are contiguous: one more than the address bits below 4 GiB that it leaves out.
pub open spec fn smrr_size(mask: u64) -> u64 {
    ((!(mask as u32 & SMRR_MASK as u32)) as u64 + 1) as u64
}

/// SMRR's range, from IA32_SMRR_PHYSBASE `base` and IA32_SMRR_PHYSMASK `mask`: its first byte and
/// its size, if `mask` is valid and selects a power-of-two size, to which the base is aligned.
pub open spec fn smrr_range(base: u64, mask: u64) -> Option<(u64, u64)> {
    let size = smrr_size(mask);
    let first = (base as u32 & SMRR_MASK as u32) as u64;
    if mask & SMRR_VALID != 0 && size & (size - 1) as u64 == 0 && first & (size - 1) as u64 == 0 {
        Some((first, size))
    } else {
        None
    }
}

/// Whether SMRR's range, from `base` and `mask`, covers the addresses from `start` to `end`, of
/// which there is at least one.
pub open spec fn smrr_covers(base: u64, mask: u64, start: u64, end: u64) -> bool {
    match smrr_range(base, mask) {
        Some((first, size)) => start < end && first <= start && end <= first + size,
        None => false,
    }
}

/// TSEG's first byte and its end: TSEGMB's and BGSM's bases, in their doublewords `tsegmb` and
/// `bgsm`.
pub open spec fn tseg(tsegmb: u32, bgsm: u32) -> (u64, u64) {
    (tsegmb as u64 & BASE_BITS, bgsm as u64 & BASE_BITS)
}

/// Whether SMRR, from IA32_SMRR_PHYSBASE `base` and IA32_SMRR_PHYSMASK `mask` as hv read them
/// (`None` where RDMSR faults), covers TSEG, from the doublewords `tsegmb` and `bgsm`.
pub open spec fn smrr_covers_tseg(
    base: Option<u64>,
    mask: Option<u64>,
    tsegmb: u32,
    bgsm: u32,
) -> bool {
    match (base, mask) {
        (Some(base), Some(mask)) => smrr_covers(
            base,
            mask,
            tseg(tsegmb, bgsm).0,
            tseg(tsegmb, bgsm).1,
        ),
        _ => false,
    }
}

/// Whether the processor may have `writer`'s feature: its highest basic CPUID leaf, `max`, reaches
/// `writer`'s, whose EAX, EBX, ECX, and EDX are `leaf`, and the bit that the feature needs is set
/// there.
pub open spec fn may_have(writer: Writer, max: u32, leaf: Seq<u32>) -> bool {
    &&& writer.leaf <= max
    &&& {
        ||| leaf[0] & writer.needs[0] != 0
        ||| leaf[1] & writer.needs[1] != 0
        ||| leaf[2] & writer.needs[2] != 0
        ||| leaf[3] & writer.needs[3] != 0
    }
}

/// Whether `value`, what `writer`'s MSR reads, has the feature on. Nothing turns it on where the CPU
/// doesn't have the feature or the MSR (`None`).
pub open spec fn on(writer: Writer, value: Option<u64>) -> bool {
    value matches Some(v) && v & writer.on != 0
}

} // verus!
