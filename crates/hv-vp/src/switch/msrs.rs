// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The switch of `SWITCHED_MSRS` between the root's values and a child's VP's around the VP's
//! runs in a dispatch (hv's DispatchVp glue, `child::Host::enter` and `leave`). Each RDMSR and
//! WRMSR of them exits to the host where hv runs nested, so the switch writes only the MSRs whose
//! two values differ, and never reads IA32_XSS back: a child's accesses to it exit, and hv's
//! handling writes the VP's record and the CPU alike, so the record already holds the CPU's value.
//! The CPU still holds the VP's value of each MSR while the VP runs, and the root's afterwards,
//! which T6 needs (`view::loaded`).

#[cfg(test)]
mod tests;

use vstd::prelude::*;

verus! {

/// IA32_XSS's place in `SWITCHED_MSRS`, and so in a record's `msrs`.
pub const XSS_SLOT: usize = 6;

/// The CPU's values of `SWITCHED_MSRS`, which hv's DispatchVp glue reads and writes with RDMSR and
/// WRMSR, by their place in `SWITCHED_MSRS`.
pub trait Msrs {
    /// The CPU's value of `SWITCHED_MSRS[slot]`.
    spec fn held(&self, slot: int) -> u64;

    /// RDMSR of `SWITCHED_MSRS[slot]`.
    fn read(&mut self, slot: usize) -> (v: u64)
        requires
            slot < 7,
        ensures
            v == old(self).held(slot as int),
            forall|j: int| #[trigger] final(self).held(j) == old(self).held(j),
    ;

    /// WRMSR of `value` to `SWITCHED_MSRS[slot]`.
    fn write(&mut self, slot: usize, value: u64)
        requires
            slot < 7,
        ensures
            final(self).held(slot as int) == value,
            forall|j: int| j != slot ==> #[trigger] final(self).held(j) == old(self).held(j),
    ;
}

/// Switches the CPU's `SWITCHED_MSRS` from place `first` on to a VP's values, `vp`, before its
/// runs, and saves the root's that the CPU held in `root`: it reads each, and writes only those
/// whose values differ. The other places, which the world switch loads itself (SVM's VMLOAD: the
/// SYSCALL MSRs and KernelGsBase), it leaves alone.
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
{
    let mut i = first;
    while i < 7
        invariant
            first <= i <= 7,
            forall|j: int|
                first <= j < i ==> #[trigger] cpu.held(j) == vp[j] && root[j] == old(cpu).held(j),
            forall|j: int| !(first <= j < i) ==> #[trigger] cpu.held(j) == old(cpu).held(j),
            forall|j: int| 0 <= j < first ==> #[trigger] root[j] == old(root)[j],
        decreases 7 - i,
    {
        let held = cpu.read(i);
        root[i] = held;
        if held != vp[i] {
            cpu.write(i, vp[i]);
        }
        i += 1;
    }
}

/// Saves a VP's values of the CPU's `SWITCHED_MSRS` from place `first` on in `vp`, after its runs,
/// and switches the CPU back to the root's, `root`: it writes only those whose values differ, and
/// reads each but IA32_XSS, whose value the CPU holds as `vp` does, since the VP's accesses to it
/// exit and hv's handling writes both. The other places it leaves alone, as `enter` does.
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
{
    let mut i = first;
    while i < 7
        invariant
            first <= i <= 7,
            first <= XSS_SLOT ==> old(cpu).held(XSS_SLOT as int) == old(vp)[XSS_SLOT as int],
            forall|j: int|
                first <= j < i ==> #[trigger] cpu.held(j) == root[j] && vp[j] == old(cpu).held(j),
            forall|j: int| !(first <= j < i) ==> #[trigger] cpu.held(j) == old(cpu).held(j),
            forall|j: int| 0 <= j < first ==> #[trigger] vp[j] == old(vp)[j],
            forall|j: int| i <= j < 7 ==> #[trigger] vp[j] == old(vp)[j],
        decreases 7 - i,
    {
        if i != XSS_SLOT {
            vp[i] = cpu.read(i);
        }
        if vp[i] != root[i] {
            cpu.write(i, root[i]);
        }
        i += 1;
    }
}

} // verus!
