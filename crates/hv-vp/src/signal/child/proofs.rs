// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about a stage B VP's INIT and SIPI in its record (`super`): where the registers that INIT
//! and a SIPI write are (`spec::init_name`), and that INIT's values fit them.

use vstd::arithmetic::power2::{lemma2_to64, pow2};
use vstd::bits::lemma_u64_shr_is_div;
use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::decode::vp::known_register;
use hv_spec::abi::field;
use hv_virt::guest::{Reg, Segment};

use super::spec::*;
use crate::exits::OWNED_CR4;
use crate::vps::regs::Loc;
use crate::vps::regs::proofs::{lemma_loc, lemma_loc_injective};
use crate::vps::regs::spec::{fits, loc, placed};

verus! {

/// INIT's CR0, 10H with CD and NW kept from `cr0`, as hv-spec's `exit::child_init_state` gives it.
pub proof fn lemma_init_cr0(cr0: u64)
    ensures
        (0x10 | (cr0 & super::super::CR0_CACHE)) as int == 0x10 + field(cr0 as nat, 29, 4) * pow2(
            29,
        ),
{
    lemma2_to64();
    lemma_u64_shr_is_div(cr0, 29);
    let y = cr0 >> 29u64;
    assert(0x10u64 | (cr0 & 0x6000_0000u64) == add(0x10u64, mul(y % 4, 0x2000_0000u64)))
        by (bit_vector)
        requires
            y == cr0 >> 29u64,
    ;
}

/// `init_name`'s `k`th register is one that v0 knows and a record holds somewhere, `init_index`
/// finds it there, and INIT's value fits its place (`init_value`), which is the pending
/// interruption's only for the 42nd, and never XCR0's.
pub proof fn lemma_init_name(k: int, signature: nat, cr0: nat)
    requires
        0 <= k < INITS,
        signature < 0x1_0000_0000,
        cr0 < 0x1_0000_0000_0000_0000,
    ensures
        init_index(init_name(k) as nat) == k,
        known_register(init_name(k) as nat),
        init_name(k) < 0x9_0000 && init_name(k) != name::TSC.0,
        placed(loc(init_name(k) as nat)),
        !(loc(init_name(k) as nat) is Zero),
        loc(init_name(k) as nat) != Loc::Xcr0,
        (loc(init_name(k) as nat) == Loc::Pending) == (k == 42),
        fits(loc(init_name(k) as nat), init_value(init_name(k) as nat, signature, cr0)),
{
    lemma_loc(init_name(k) as nat);
    lemma2_to64();
    assert(OWNED_CR4 == 0x1_0388_6000) by (compute_only);
    assert(0u64 & 0x1_0388_6000u64 == 0 && 0u64 & 1u64 == 0) by (bit_vector);
}

/// Two of the registers that INIT writes have different places.
pub proof fn lemma_init_apart(j: int, k: int)
    requires
        0 <= j < INITS,
        0 <= k < INITS,
        j != k,
    ensures
        loc(init_name(j) as nat) != loc(init_name(k) as nat),
{
    lemma_init_name(j, 0, 0);
    lemma_init_name(k, 0, 0);
    if loc(init_name(j) as nat) == loc(init_name(k) as nat) {
        lemma_loc_injective(init_name(j) as nat, init_name(k) as nat);
    }
}

/// CS and RIP, which a SIPI writes, are where a record holds them, and two of INIT's registers.
pub proof fn lemma_start_names()
    ensures
        loc(name::CS.0 as nat) == Loc::Segment(Segment::Cs),
        loc(name::RIP.0 as nat) == Loc::Block(Reg::Rip),
        init_name(19) == name::CS.0 && init_name(16) == name::RIP.0,
{
}

} // verus!
