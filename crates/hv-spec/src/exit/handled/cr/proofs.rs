// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about the effect of a child's access to a control register (`super`).

use vstd::prelude::*;

use super::*;
use crate::abi::registers::{EAX, EBX, ECX, Table, cr4_allowed, gate, reports};

verus! {

/// No CPUID table lets a VP set a bit of `CR4_REFUSED` (`abi::registers::cr4_allowed`): hv refuses
/// a child only the CR4 bits that SetVpRegisters would refuse it too.
pub proof fn lemma_refused_disallowed(t: Table)
    ensures
        cr4_allowed(t) & CR4_REFUSED == 0,
{
    let umip = gate(reports(t, 7, 0, ECX, 2), 0x800);
    let la57 = gate(reports(t, 7, 0, ECX, 16), 0x1000);
    let fsgsbase = gate(reports(t, 7, 0, EBX, 0), 0x1_0000);
    let pcide = gate(reports(t, 1, 0, ECX, 17), 0x2_0000);
    let osxsave = gate(reports(t, 1, 0, ECX, 26), 0x4_0000);
    let smep = gate(reports(t, 7, 0, EBX, 7), 0x10_0000);
    let smap = gate(reports(t, 7, 0, EBX, 20), 0x20_0000);
    let pke = gate(reports(t, 7, 0, ECX, 3), 0x40_0000);
    let lass = gate(reports(t, 7, 1, EAX, 6), 0x800_0000);
    let lam_sup = gate(reports(t, 7, 1, EAX, 26), 0x1000_0000);
    let low = 0x7ffu64 | umip | la57 | fsgsbase | pcide | osxsave;
    assert(low & 0x1_0388_6000u64 == 0) by (bit_vector)
        requires
            low == 0x7ffu64 | umip | la57 | fsgsbase | pcide | osxsave,
            umip == 0 || umip == 0x800,
            la57 == 0 || la57 == 0x1000,
            fsgsbase == 0 || fsgsbase == 0x1_0000,
            pcide == 0 || pcide == 0x2_0000,
            osxsave == 0 || osxsave == 0x4_0000,
    ;
    assert((low | smep | smap | pke | lass | lam_sup) & 0x1_0388_6000u64 == 0) by (bit_vector)
        requires
            low & 0x1_0388_6000u64 == 0,
            smep == 0 || smep == 0x10_0000,
            smap == 0 || smap == 0x20_0000,
            pke == 0 || pke == 0x40_0000,
            lass == 0 || lass == 0x800_0000,
            lam_sup == 0 || lam_sup == 0x1000_0000,
    ;
}

} // verus!
