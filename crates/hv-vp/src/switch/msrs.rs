// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The switch of `SWITCHED_MSRS` between the root's values and a child's VP's around the VP's
//! runs in a dispatch (hv's DispatchVp glue, `child::Host::enter` and `leave`). Each RDMSR and
//! WRMSR of them exits to the host where hv runs nested, so the switch writes only the MSRs whose
//! two values differ, but LSTAR and CSTAR (`always_written`), and never reads IA32_XSS back: a
//! child's accesses to it exit, and hv's handling writes the VP's record and the CPU alike, so the
//! record already holds the CPU's value. The CPU still holds the VP's value of each MSR while the
//! VP runs, and the root's afterwards, which T6 needs (`view::loaded`).

#[cfg(test)]
mod tests;

use vstd::prelude::*;

use hv_virt::block::ControlBlock;

#[cfg(verus_keep_ghost)]
use super::spec::first_msr;

verus! {

/// IA32_LSTAR's place in `SWITCHED_MSRS`, and so in a record's `msrs`.
pub const LSTAR_SLOT: usize = 1;

/// IA32_CSTAR's place in `SWITCHED_MSRS`, and so in a record's `msrs`.
pub const CSTAR_SLOT: usize = 2;

/// IA32_XSS's place in `SWITCHED_MSRS`, and so in a record's `msrs`.
pub const XSS_SLOT: usize = 6;

/// Whether the switch writes `SWITCHED_MSRS[slot]` even where the root's and the VP's values are
/// equal: LSTAR and CSTAR, which hold the root kernel's syscall entry points. A child writes its own
/// natively, so if their writes were skipped where the values match, a child could time its round
/// trips to its VMM to test guesses of the root's values, and find the root kernel's KASLR slide.
/// The others hold none of the root kernel's addresses, and two kernels' LSTAR and CSTAR rarely
/// match, so always writing these two costs little.
pub open spec fn always_written(slot: int) -> bool {
    slot == LSTAR_SLOT as int || slot == CSTAR_SLOT as int
}

/// The place in `SWITCHED_MSRS` where `enter` and `leave` start around the runs of a child of
/// backend `B`: past the ones that the backend switches itself, if it does (`spec::first_msr`).
pub fn first<B: ControlBlock>() -> (slot: usize)
    ensures
        slot == first_msr::<B>(),
{
    if B::syscall_in_block() {
        5
    } else {
        0
    }
}

/// The CPU's values of `SWITCHED_MSRS`, which hv's DispatchVp glue reads and writes with RDMSR and
/// WRMSR, by their place in `SWITCHED_MSRS`.
pub trait Msrs {
    /// The CPU's value of `SWITCHED_MSRS[slot]`.
    spec fn held(&self, slot: int) -> u64;

    /// How many WRMSRs of `SWITCHED_MSRS[slot]` there have been, which says which ones the switch
    /// writes.
    spec fn writes(&self, slot: int) -> int;

    /// RDMSR of `SWITCHED_MSRS[slot]`.
    fn read(&mut self, slot: usize) -> (v: u64)
        requires
            slot < 7,
        ensures
            v == old(self).held(slot as int),
            forall|j: int| #[trigger] final(self).held(j) == old(self).held(j),
            forall|j: int| #[trigger] final(self).writes(j) == old(self).writes(j),
    ;

    /// WRMSR of `value` to `SWITCHED_MSRS[slot]`.
    fn write(&mut self, slot: usize, value: u64)
        requires
            slot < 7,
        ensures
            final(self).held(slot as int) == value,
            final(self).writes(slot as int) == old(self).writes(slot as int) + 1,
            forall|j: int| j != slot ==> #[trigger] final(self).held(j) == old(self).held(j),
            forall|j: int| j != slot ==> #[trigger] final(self).writes(j) == old(self).writes(j),
    ;
}

/// Switches the CPU's `SWITCHED_MSRS[slot]` to `value`, and returns the value that it held:
/// `known` where `read` is false, which the CPU holds then, and RDMSR's otherwise. It writes
/// `value` where the values differ, or the MSR is one that the switch always writes.
fn switch_one<M: Msrs>(cpu: &mut M, slot: usize, value: u64, read: bool, known: u64) -> (held: u64)
    requires
        slot < 7,
        !read ==> old(cpu).held(slot as int) == known,
    ensures
        held == old(cpu).held(slot as int),
        final(cpu).held(slot as int) == value,
        forall|j: int| j != slot ==> #[trigger] final(cpu).held(j) == old(cpu).held(j),
        forall|j: int| #[trigger]
            final(cpu).writes(j) == old(cpu).writes(j) + if j == slot && (always_written(j) || old(
                cpu,
            ).held(j) != value) {
                1int
            } else {
                0int
            },
{
    let held = if read {
        cpu.read(slot)
    } else {
        known
    };
    if slot == LSTAR_SLOT || slot == CSTAR_SLOT || held != value {
        cpu.write(slot, value);
    }
    held
}

/// Switches the CPU's `SWITCHED_MSRS` from place `first` on to a VP's values, `vp`, before its
/// runs, and saves the root's that the CPU held in `root`: it reads each, and writes those whose
/// values differ, and the ones that it always writes. The other places, which the world switch
/// loads itself (SVM's VMLOAD: the SYSCALL MSRs and KernelGsBase), it leaves alone.
pub fn enter<M: Msrs>(cpu: &mut M, first: usize, vp: &[u64; 7], root: &mut [u64; 7])
    requires
        first <= 7,
    ensures
        forall|j: int|
            first <= j < 7 ==> #[trigger] final(cpu).held(j) == vp[j] && final(root)[j] == old(
                cpu,
            ).held(j),
        forall|j: int| !(first <= j < 7) ==> #[trigger] final(cpu).held(j) == old(cpu).held(j),
        forall|j: int| 0 <= j < first ==> #[trigger] final(root)[j] == old(root)[j],
        forall|j: int| #[trigger]
            final(cpu).writes(j) == old(cpu).writes(j) + if first <= j < 7 && (always_written(j)
                || old(cpu).held(j) != vp[j]) {
                1int
            } else {
                0int
            },
{
    let mut i = first;
    while i < 7
        invariant
            first <= i <= 7,
            forall|j: int| first <= j < i ==> #[trigger] cpu.held(j) == vp[j],
            forall|j: int| first <= j < i ==> #[trigger] root[j] == old(cpu).held(j),
            forall|j: int| !(first <= j < i) ==> #[trigger] cpu.held(j) == old(cpu).held(j),
            forall|j: int| 0 <= j < first ==> #[trigger] root[j] == old(root)[j],
            forall|j: int| #[trigger]
                cpu.writes(j) == old(cpu).writes(j) + if first <= j < i && (always_written(j)
                    || old(cpu).held(j) != vp[j]) {
                    1int
                } else {
                    0int
                },
        decreases 7 - i,
    {
        root[i] = switch_one(cpu, i, vp[i], true, 0);
        i += 1;
    }
}

/// Saves a VP's values of the CPU's `SWITCHED_MSRS` from place `first` on in `vp`, after its runs,
/// and switches the CPU back to the root's, `root`: it writes those whose values differ, and the
/// ones that it always writes, and reads each but IA32_XSS, whose value the CPU holds as `vp` does,
/// since the VP's accesses to it exit and hv's handling writes both. The other places it leaves
/// alone, as `enter` does.
pub fn leave<M: Msrs>(cpu: &mut M, first: usize, root: &[u64; 7], vp: &mut [u64; 7])
    requires
        first <= 7,
        first <= XSS_SLOT ==> old(cpu).held(XSS_SLOT as int) == old(vp)[XSS_SLOT as int],
    ensures
        forall|j: int|
            first <= j < 7 ==> #[trigger] final(cpu).held(j) == root[j] && final(vp)[j] == old(
                cpu,
            ).held(j),
        forall|j: int| !(first <= j < 7) ==> #[trigger] final(cpu).held(j) == old(cpu).held(j),
        forall|j: int| 0 <= j < first ==> #[trigger] final(vp)[j] == old(vp)[j],
        forall|j: int| #[trigger]
            final(cpu).writes(j) == old(cpu).writes(j) + if first <= j < 7 && (always_written(j)
                || old(cpu).held(j) != root[j]) {
                1int
            } else {
                0int
            },
{
    let mut i = first;
    while i < 7
        invariant
            first <= i <= 7,
            first <= XSS_SLOT ==> old(cpu).held(XSS_SLOT as int) == old(vp)[XSS_SLOT as int],
            forall|j: int| first <= j < i ==> #[trigger] cpu.held(j) == root[j],
            forall|j: int| first <= j < i ==> #[trigger] vp[j] == old(cpu).held(j),
            forall|j: int| !(first <= j < i) ==> #[trigger] cpu.held(j) == old(cpu).held(j),
            forall|j: int| 0 <= j < first ==> #[trigger] vp[j] == old(vp)[j],
            forall|j: int| i <= j < 7 ==> #[trigger] vp[j] == old(vp)[j],
            forall|j: int| #[trigger]
                cpu.writes(j) == old(cpu).writes(j) + if first <= j < i && (always_written(j)
                    || old(cpu).held(j) != root[j]) {
                    1int
                } else {
                    0int
                },
        decreases 7 - i,
    {
        vp[i] = switch_one(cpu, i, root[i], i != XSS_SLOT, vp[i]);
        i += 1;
    }
}

} // verus!
