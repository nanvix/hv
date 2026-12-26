// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about the effect of a child's access to a control register (`super`).

use vstd::prelude::*;

use hv_hwspec::cr::{cr4_bit_if, cr4_supported};

use super::super::msr::proofs::lemma_view_table;
use super::super::msr::view_table;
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

/// The CR4 bits that a child's MOV may set (`child_cr4_features`) are the ones that SetVpRegisters
/// takes (`abi::registers::cr4_allowed`) for a VP whose CPUID table reports every feature that hv's
/// CPUs have. So none of them is one of `CR4_REFUSED`'s, whose features hv hides.
pub proof fn lemma_cr4_settable()
    ensures
        cr4_supported(child_cr4_features()) == cr4_allowed(
            view_table(|leaf: nat, subleaf: nat| host_cpuid((leaf, subleaf))),
        ),
        cr4_supported(child_cr4_features()) & CR4_REFUSED == 0,
{
    let f = child_cr4_features();
    let host = |leaf: nat, subleaf: nat| host_cpuid((leaf, subleaf));
    lemma_view_table(host, 1, 0);
    lemma_view_table(host, 7, 0);
    lemma_view_table(host, 7, 1);
    lemma_refused_disallowed(view_table(host));
    let (umip, la57) = (cr4_bit_if(f.umip, 0x800), cr4_bit_if(f.la57, 0x1000));
    let (fsgsbase, pcide) = (cr4_bit_if(f.fsgsbase, 0x1_0000), cr4_bit_if(f.pcid, 0x2_0000));
    let (osxsave, smep) = (cr4_bit_if(f.xsave, 0x4_0000), cr4_bit_if(f.smep, 0x10_0000));
    let (smap, pke) = (cr4_bit_if(f.smap, 0x20_0000), cr4_bit_if(f.pku, 0x40_0000));
    let (lass, lam) = (cr4_bit_if(f.lass, 0x800_0000), cr4_bit_if(f.lam, 0x1000_0000));
    assert(0x7ff | (umip | la57 | 0 | 0 | fsgsbase | pcide | osxsave | 0 | smep | smap) | pke | 0
        | 0 | 0 | lass | lam | 0 == 0x7ff | umip | la57 | fsgsbase | pcide | osxsave | smep | smap
        | pke | lass | lam) by (bit_vector);
}

} // verus!
