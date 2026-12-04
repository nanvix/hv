// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The local APIC timer's TSC-deadline mode (SDM Vol. 3A §13.5.4, §13.5.4.1, Table 13-2, and
//! Figure 13-8), on a processor that supports it (CPUID.01H:ECX[24] = 1): the timer modes that
//! the LVT timer entry selects, the IA32_TSC_DEADLINE MSR, which arms and disarms the timer, the
//! timer's expiry, and the count registers in TSC-deadline mode. The timer's state is the
//! deadline, which power-up, reset, and INIT leave 0.
//!
//! Left out: the one-shot and periodic modes, and the spurious interrupts that, the SDM warns,
//! races may deliver after software disarms the timer or postpones its deadline.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::lapic::access::{Apic, LVT_MASK, lvt_index};
#[cfg(verus_only)]
use crate::lapic::receive_fixed;
#[cfg(verus_only)]
use crate::lapic::regs::Lvt;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The LVT timer entry's timer mode, bits 18:17 (Table 13-2): 00b one-shot, 01b periodic, 10b
/// TSC-deadline, and 11b reserved.
pub open spec fn timer_mode(a: Apic) -> u64 {
    bits(a.lvt[lvt_index(Lvt::Timer)] as u64, 18, 17)
}

/// Whether RDMSR of IA32_TSC_DEADLINE (6E0H) may read `value` when the deadline is `deadline`:
/// the deadline in TSC-deadline mode, and 0 in the one-shot and periodic modes. The SDM doesn't
/// say what the reserved mode reads.
pub open spec fn deadline_read_allows(a: Apic, deadline: u64, value: u64) -> bool {
    if timer_mode(a) == 2 {
        value == deadline
    } else if timer_mode(a) < 2 {
        value == 0
    } else {
        true
    }
}

/// Whether WRMSR of `value` to IA32_TSC_DEADLINE may change the deadline from `pre` to `post`: in
/// TSC-deadline mode, the deadline becomes `value`, which arms the timer, or disarms it if 0; the
/// one-shot and periodic modes ignore the write. The SDM doesn't say what the reserved mode does.
pub open spec fn deadline_write_allows(a: Apic, pre: u64, value: u64, post: u64) -> bool {
    if timer_mode(a) == 2 {
        post == value
    } else if timer_mode(a) < 2 {
        post == pre
    } else {
        true
    }
}

/// The deadline after a change of the registers from `pre` to `post`, such as a write to the LVT
/// timer entry or an INIT, from `deadline`: a change of timer mode disarms the timer.
pub open spec fn deadline_after(pre: Apic, post: Apic, deadline: u64) -> u64 {
    if timer_mode(pre) != timer_mode(post) {
        0
    } else {
        deadline
    }
}

/// Whether the timer expires at TSC value `tsc`: it's armed in TSC-deadline mode, and `tsc` has
/// reached the deadline. Both are 64-bit unsigned integers.
pub open spec fn due(a: Apic, deadline: u64, tsc: u64) -> bool {
    timer_mode(a) == 2 && deadline != 0 && tsc >= deadline
}

/// Whether the timer's expiry may take the APIC from `pre` to `post` and the deadline from
/// `deadline` to `after`: the timer disarms itself, clearing the deadline, and the APIC takes the
/// LVT timer entry's vector as an edge-triggered fixed interrupt (`lapic::receive_fixed`). A
/// masked entry delivers nothing, and the SDM doesn't say whether the timer then disarms.
pub open spec fn expire_allows(pre: Apic, deadline: u64, post: Apic, after: u64) -> bool {
    let entry = pre.lvt[lvt_index(Lvt::Timer)];
    if entry & LVT_MASK != 0 {
        post == pre && (after == 0 || after == deadline)
    } else {
        &&& after == 0
        &&& receive_fixed(pre.ints, post.ints, (entry & 0xff) as u8, false)
        &&& post == Apic { ints: post.ints, ..pre }
    }
}

/// Whether a read of the current-count register may return `value`: 0 in TSC-deadline mode, where
/// the initial-count register also ignores writes. The one-shot and periodic modes are left to a
/// later model.
pub open spec fn count_read_allows(a: Apic, value: u64) -> bool {
    timer_mode(a) == 2 ==> value == 0
}

} // verus!
