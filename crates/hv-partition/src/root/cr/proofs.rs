// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the root's control-register ownership guarantees.

use vstd::prelude::*;

use super::spec::{actual_cr0, actual_cr4, cr4_write_exits, visible_cr4};
use super::*;

verus! {

/// The root runs with CR0.NE set, as VMX operation needs, and otherwise with its own CR0.
pub proof fn lemma_cr0(visible: u64)
    ensures
        actual_cr0(visible) & CR0_NE == CR0_NE,
        actual_cr0(visible) & !CR0_NE == visible & !CR0_NE,
{
    lemma_or(visible, CR0_NE);
}

/// The root runs with CR4.VMXE set and SMXE, UINTR, and FRED clear, and otherwise with its own CR4,
/// which it reads back unchanged, since it never has an owned bit set.
pub proof fn lemma_cr4(visible: u64)
    ensures
        actual_cr4(visible) & CR4_VMXE == CR4_VMXE,
        actual_cr4(visible) & (CR4_SMXE | CR4_UINTR | CR4_FRED) == 0,
        visible_cr4(actual_cr4(visible)) == visible & !CR4_OWNED,
        visible & CR4_OWNED == 0 ==> visible_cr4(actual_cr4(visible)) == visible,
{
    assert(CR4_OWNED == CR4_VMXE | (CR4_SMXE | CR4_UINTR | CR4_FRED)) by (compute);
    assert(CR4_VMXE & (CR4_SMXE | CR4_UINTR | CR4_FRED) == 0) by (compute);
    assert(CR4_SHADOW & CR4_OWNED == 0) by (compute);
    lemma_cr4_bits(visible, CR4_OWNED, CR4_VMXE, CR4_SMXE | CR4_UINTR | CR4_FRED);
}

/// A CR4 write exits exactly when it sets a bit that hv owns.
pub proof fn lemma_cr4_write(value: u64)
    ensures
        cr4_write_exits(value) == (value & CR4_OWNED != 0),
{
    assert(CR4_SHADOW == 0) by (compute);
    lemma_xor_zero(value, CR4_OWNED);
}

#[verifier::bit_vector]
proof fn lemma_or(x: u64, m: u64)
    ensures
        (x | m) & m == m,
        (x | m) & !m == x & !m,
{
}

/// Clearing the owned bits `owned` of `v` and setting `vmxe`, one of them, gives a value with `vmxe`
/// set and the other owned bits `others` clear, which reads back as `v` without them.
#[verifier::bit_vector]
proof fn lemma_cr4_bits(v: u64, owned: u64, vmxe: u64, others: u64)
    requires
        owned == vmxe | others,
        vmxe & others == 0,
    ensures
        ((v & !owned) | vmxe) & vmxe == vmxe,
        ((v & !owned) | vmxe) & others == 0,
        (((v & !owned) | vmxe) & !owned) | 0u64 == v & !owned,
        v & owned == 0 ==> (((v & !owned) | vmxe) & !owned) | 0u64 == v,
{
}

#[verifier::bit_vector]
proof fn lemma_xor_zero(x: u64, m: u64)
    ensures
        (x ^ 0u64) & m == x & m,
{
}

} // verus!
