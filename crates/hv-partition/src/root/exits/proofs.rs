// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Why the root's exit decisions match the processor: hv-hwspec's models of XSETBV and of MOV to
//! CR4, and hv-virt's statement of when a CR4 write exits.

use vstd::prelude::*;

use hv_hwspec::cr::{
    Cr4Features, CrState, cr4_bit_if, cr4_supported, mov_to_cr4_faults, xsetbv_faults,
};
use hv_virt::guest::Owned;

use crate::root::cr::CR4_SHADOW;
use crate::root::cr::spec::{cr4_mask, cr4_write_exits};

verus! {

/// hv's own XSETBV, which loads XCR0 for the root, doesn't fault: the root's view reports a
/// subset of the processor's XCR0 states, and whether XSETBV faults depends on those states only
/// through that set.
pub proof fn lemma_xsetbv_monotone(ecx: u32, value: u64, view: u64, cpu: u64)
    requires
        view & !cpu == 0,
        !xsetbv_faults(ecx, value, view),
    ensures
        !xsetbv_faults(ecx, value, cpu),
{
    lemma_subset(value, view, cpu);
}

/// The root's CR4 write exits as hv-virt's interface says (VMX's, by hv-vmx's `lemma_cr_exits`):
/// where it differs from what the root reads in a bit that hv owns (`Owned::write_exits`).
pub proof fn lemma_cr4_exits(value: u64, hide_cet: bool)
    ensures
        cr4_write_exits(value, hide_cet) == (Owned {
            mask: cr4_mask(hide_cet),
            shadow: CR4_SHADOW,
        }).write_exits(value),
{
}

/// A CR4 write of the root's that exits faults on a processor without VMX, SMX, user interrupts,
/// and FRED, and without CET where the root's CPUID view hides it, which is what that view
/// reports: so hv's #GP is what the root would get from such a processor.
pub proof fn lemma_cr4_write_faults(f: Cr4Features, s: CrState, value: u64, hide_cet: bool)
    requires
        cr4_write_exits(value, hide_cet),
        !f.vmx && !f.smx && !f.uintr && !f.fred,
        hide_cet ==> !f.cet,
    ensures
        mov_to_cr4_faults(f, s, value),
{
    crate::root::cr::proofs::lemma_cr4_write(value, hide_cet);
    let owned = cr4_mask(hide_cet);
    if hide_cet {
        assert(cr4_mask(true) == 0x1_0280_6000) by (compute);
    } else {
        assert(cr4_mask(false) == 0x1_0200_6000) by (compute);
    }
    lemma_bit_if(f.umip, 0x800);
    lemma_bit_if(f.la57, 0x1000);
    lemma_bit_if(f.fsgsbase, 0x1_0000);
    lemma_bit_if(f.pcid, 0x2_0000);
    lemma_bit_if(f.xsave, 0x4_0000);
    lemma_bit_if(f.key_locker, 0x8_0000);
    lemma_bit_if(f.smep, 0x10_0000);
    lemma_bit_if(f.smap, 0x20_0000);
    lemma_bit_if(f.pku, 0x40_0000);
    lemma_bit_if(f.cet, 0x80_0000);
    lemma_bit_if(f.pks, 0x100_0000);
    lemma_bit_if(f.lass, 0x800_0000);
    lemma_bit_if(f.lam, 0x1000_0000);
    lemma_supported(
        cr4_supported(f),
        cr4_bit_if(f.umip, 0x800),
        cr4_bit_if(f.la57, 0x1000),
        cr4_bit_if(f.vmx, 0x2000),
        cr4_bit_if(f.smx, 0x4000),
        cr4_bit_if(f.fsgsbase, 0x1_0000),
        cr4_bit_if(f.pcid, 0x2_0000),
        cr4_bit_if(f.xsave, 0x4_0000),
        cr4_bit_if(f.key_locker, 0x8_0000),
        cr4_bit_if(f.smep, 0x10_0000),
        cr4_bit_if(f.smap, 0x20_0000),
        cr4_bit_if(f.pku, 0x40_0000),
        cr4_bit_if(f.cet, 0x80_0000),
        cr4_bit_if(f.pks, 0x100_0000),
        cr4_bit_if(f.uintr, 0x200_0000),
        cr4_bit_if(f.lass, 0x800_0000),
        cr4_bit_if(f.lam, 0x1000_0000),
        cr4_bit_if(f.fred, 0x1_0000_0000),
        owned,
    );
    lemma_owned_unsupported(value, cr4_supported(f), owned);
}

/// `cr4_bit_if` gives `bit` or 0, both within `bit`.
proof fn lemma_bit_if(supported: bool, bit: u64)
    ensures
        cr4_bit_if(supported, bit) & !bit == 0,
{
    lemma_self(bit);
}

#[verifier::bit_vector]
proof fn lemma_self(c: u64)
    ensures
        c & !c == 0,
        0u64 & !c == 0,
{
}

/// XSETBV's AVX-512 condition, on bits 7:5 of XCR0.
#[verifier::bit_vector]
pub(super) proof fn lemma_avx512(v: u64)
    ensures
        ((v & 0xe0) >> 5u64 == 0) == (v & 0xe0 == 0),
        ((v & 0xe0) >> 5u64 == 7) == (v & 0xe0 == 0xe0),
{
}

#[verifier::bit_vector]
proof fn lemma_subset(value: u64, view: u64, cpu: u64)
    requires
        view & !cpu == 0,
        value & !view == 0,
    ensures
        value & !cpu == 0,
{
}

/// With VMX, SMX, user interrupts, and FRED unsupported, and CET too where hv owns its bit, the CR4
/// bits that hv owns, `owned`, are reserved. Naming the supported mask keeps the feature union
/// out of the disjointness fact that the caller uses.
#[verifier::bit_vector]
proof fn lemma_supported(
    supported: u64,
    umip: u64,
    la57: u64,
    vmxe: u64,
    smxe: u64,
    fsgsbase: u64,
    pcide: u64,
    osxsave: u64,
    kl: u64,
    smep: u64,
    smap: u64,
    pke: u64,
    cet: u64,
    pks: u64,
    uintr: u64,
    lass: u64,
    lam_sup: u64,
    fred: u64,
    owned: u64,
)
    requires
        supported == 0x7ffu64 | (umip | la57 | vmxe | smxe | fsgsbase | pcide | osxsave | kl | smep
            | smap) | pke | cet | pks | uintr | lass | lam_sup | fred,
        umip & !0x800u64 == 0,
        la57 & !0x1000u64 == 0,
        vmxe == 0,
        smxe == 0,
        fsgsbase & !0x1_0000u64 == 0,
        pcide & !0x2_0000u64 == 0,
        osxsave & !0x4_0000u64 == 0,
        kl & !0x8_0000u64 == 0,
        smep & !0x10_0000u64 == 0,
        smap & !0x20_0000u64 == 0,
        pke & !0x40_0000u64 == 0,
        cet & !0x80_0000u64 == 0,
        pks & !0x100_0000u64 == 0,
        uintr == 0,
        lass & !0x800_0000u64 == 0,
        lam_sup & !0x1000_0000u64 == 0,
        fred == 0,
        owned == 0x1_0200_6000u64 || (owned == 0x1_0280_6000u64 && cet == 0),
    ensures
        supported & owned == 0,
{
}

#[verifier::bit_vector]
proof fn lemma_owned_unsupported(value: u64, supported: u64, owned: u64)
    requires
        value & owned != 0,
        supported & owned == 0,
    ensures
        value & !supported != 0,
{
}

} // verus!
