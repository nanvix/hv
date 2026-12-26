// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about a stage B VP's INIT and SIPI in its record (`super`): where the registers that INIT
//! writes are (`spec::init_name`), that INIT's values fit them and the saved ones fit back, and
//! what the record's view reads once INIT or a SIPI wrote them: hv-spec's `exit::child_init_state`
//! and `exit::sipi_state`.

use vstd::arithmetic::power2::{lemma2_to64, pow2};
use vstd::bits::lemma_u64_shr_is_div;
use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::decode::vp::known_register;
use hv_spec::abi::field;
use hv_spec::abi::registers::proofs::lemma_none_external;
use hv_spec::abi::xsave::{XSAVE_REST, area_size, mxcsr_byte};
use hv_spec::exit::{CHILD_CODE_ATTRIBUTES, child_init_state, init_state, sipi_state};
use hv_spec::prim::RegId;
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Reg, Segment};

use super::spec::*;
use crate::exits::HIDDEN_CR4;
use crate::inputs::lemma_interrupt_small;
use crate::record::Record;
use crate::vps::regs::Loc;
use crate::vps::regs::proofs::{lemma_loc, lemma_loc_injective};
use crate::vps::regs::spec::{area, at, fits, held, kept, loc, names, placed, value};
use crate::vps::xsave::proofs::lemma_rest_kept;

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
    assert(HIDDEN_CR4 == 0x1_0388_6000) by (compute_only);
    assert(0u64 & 0x1_0388_6000u64 == 0 && 0u64 & 1u64 == 0) by (bit_vector);
}

/// Where `init_index` finds a register, `init_name` has it.
pub proof fn lemma_init_index(n: nat)
    requires
        init_index(n) < INITS,
    ensures
        init_name(init_index(n)) as nat == n,
{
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

/// The registers that `restore` puts back as the record held them, rather than by name, are those
/// in CR0's, CR4's, CR8's, the pending interruption's and pending event 0's places.
pub proof fn lemma_tail_places()
    ensures
        forall|m: Loc|
            none_init(m, NAMED, INITS) == (m != Loc::Cr0 && m != Loc::Cr4 && m != Loc::Cr8 && m
                != Loc::Pending && m != Loc::Event),
{
    assert forall|m: Loc|
        none_init(m, NAMED, INITS) == (m != Loc::Cr0 && m != Loc::Cr4 && m != Loc::Cr8 && m
            != Loc::Pending && m != Loc::Event) by {
        assert(loc(init_name(39) as nat) == Loc::Cr0 && loc(init_name(40) as nat) == Loc::Cr4);
        assert(loc(init_name(41) as nat) == Loc::Cr8 && loc(init_name(42) as nat) == Loc::Pending);
        assert(loc(init_name(43) as nat) == Loc::Event);
    }
}

/// The value that record `before` holds for `init_name`'s `k`th register, one that `restore`
/// writes back by name, fits its place.
pub proof fn lemma_saved_fits<B: ControlBlock>(before: Record<B>, k: int)
    requires
        0 <= k < NAMED,
    ensures
        fits(loc(init_name(k) as nat), at(before, loc(init_name(k) as nat))),
{
    let g = before.block.guest();
    before.block.lemma_regs_fit();
    lemma_init_name(k, 0, 0);
    if k == 26 || k == 27 {
        let (base, limit) = if k == 26 {
            (g.reg(Reg::GdtrBase), g.reg(Reg::GdtrLimit))
        } else {
            (g.reg(Reg::IdtrBase), g.reg(Reg::IdtrLimit))
        };
        assert(Reg::GdtrLimit.fits(g.reg(Reg::GdtrLimit)));
        assert(Reg::IdtrLimit.fits(g.reg(Reg::IdtrLimit)));
        assert((((limit as u128) << 48u128) | ((base as u128) << 64u128)) % 0x1_0000_0000_0000 == 0)
            by (bit_vector)
            requires
                limit <= 0xffff,
        ;
    } else if k == 37 {
        lemma_interrupt_small(g.shadow, g.nmi_blocked);
    }
}

/// Every register that INIT writes is a register that a record's view holds (`names`), and so is
/// PENDING_EVENT1, which v0 holds at zero, nowhere.
proof fn lemma_init_names()
    ensures
        forall|k: int| 0 <= k < INITS ==> #[trigger] names().contains(init_name(k) as nat),
        names().contains(name::PENDING_EVENT1.0 as nat),
        loc(name::PENDING_EVENT1.0 as nat) is Zero,
{
    assert forall|k: int| 0 <= k < INITS implies #[trigger] names().contains(
        init_name(k) as nat,
    ) by {
        lemma_init_name(k, 0, 0);
    }
}

/// A record that INIT wrote (`inited`), keeping its other parts, has the view that hv-spec's
/// `exit::child_init_state` gives `before`'s, for the child's signature: INIT's register values,
/// with CD and NW kept from the CR0 that `before` reads, and `before`'s other registers, its XSAVE
/// state among them.
pub proof fn lemma_init_held<B: ControlBlock>(before: Record<B>, after: Record<B>, signature: nat)
    requires
        kept(before, after),
        inited(before, after, signature, at(before, Loc::Cr0) as nat),
        signature < 0x1_0000_0000,
        area_size(before.limits.features) <= area(before).len(),
    ensures
        held(after, after.limits.features) == child_init_state(
            held(before, before.limits.features),
            signature,
        ),
{
    let e = before.limits.features;
    let (a, b) = (held(after, e), held(before, e));
    let cr0 = at(before, Loc::Cr0) as nat;
    let s = child_init_state(b, signature);
    reveal(init_state);
    lemma_init_names();
    assert forall|k: int|
        0 <= k < area_size(e) && !(24 <= k < 28) && !(160 <= k < 416) && k
            != 512 implies #[trigger] area(after)[k] == area(before)[k] by {
        assert(!mxcsr_byte(k));
    }
    lemma_rest_kept(e, area(after), area(before));
    assert(names().contains(name::CR0.0 as nat));
    assert(b[name::CR0.0 as nat] == cr0);
    // INIT clears the pending interruption, and so its PIC origin.
    let o = name::PENDING_INTERRUPTION_ORIGIN.0 as nat;
    assert(a[o] == s[o]) by {
        lemma_init_name(42, signature, cr0);
        assert(init_name(42) == name::PENDING_INTERRUPTION.0);
        assert(at(after, Loc::Pending) == 0);
        lemma_none_external();
    }
    assert forall|n: RegId| #[trigger] names().contains(n) implies a[n] == s[n] by {
        if n != o && n != XSAVE_REST {
            lemma_loc(n);
            if init_index(n) < INITS {
                lemma_init_index(n);
                let j = init_index(n);
                assert(at(after, loc(init_name(j) as nat)) == init_value(
                    init_name(j) as nat,
                    signature,
                    cr0,
                ));
            } else if n != name::PENDING_EVENT1.0 {
                assert forall|j: int| 0 <= j < INITS implies loc(n) != loc(
                    #[trigger] init_name(j) as nat,
                ) by {
                    lemma_init_name(j, 0, 0);
                    if loc(n) == loc(init_name(j) as nat) {
                        lemma_loc_injective(n, init_name(j) as nat);
                    }
                }
                assert(at(after, loc(n)) == at(before, loc(n)));
            }
        }
    }
    assert(a =~= s);
}

/// A record that a SIPI with `vector` wrote, keeping its other parts and its mark of the PIC's
/// delivery, has the view that hv-spec's `exit::sipi_state` gives `before`'s: CS at the vector's
/// page, with the child's code attributes, and RIP 0.
pub proof fn lemma_start_held<B: ControlBlock>(before: Record<B>, after: Record<B>, vector: nat)
    requires
        kept(before, after),
        after.redo_pic == before.redo_pic,
        at(after, Loc::Segment(Segment::Cs)) == sipi_cs(vector),
        at(after, Loc::Block(Reg::Rip)) == 0,
        forall|m: Loc|
            #![trigger at(after, m)]
            placed(m) && m != Loc::Segment(Segment::Cs) && m != Loc::Block(Reg::Rip) ==> at(
                after,
                m,
            ) == at(before, m),
        area_size(before.limits.features) <= area(before).len(),
    ensures
        held(after, after.limits.features) == sipi_state(
            held(before, before.limits.features),
            vector,
            CHILD_CODE_ATTRIBUTES,
        ),
{
    let e = before.limits.features;
    let (a, b) = (held(after, e), held(before, e));
    let s = sipi_state(b, vector, CHILD_CODE_ATTRIBUTES);
    reveal(sipi_state);
    lemma_start_names();
    lemma_init_names();
    assert forall|k: int|
        0 <= k < area_size(e) && !(24 <= k < 28) && !(160 <= k < 416) && k
            != 512 implies #[trigger] area(after)[k] == area(before)[k] by {
        assert(!mxcsr_byte(k));
    }
    lemma_rest_kept(e, area(after), area(before));
    assert forall|n: RegId| #[trigger] names().contains(n) implies a[n] == s[n] by {
        if n != XSAVE_REST && n != name::CS.0 && n != name::RIP.0 {
            lemma_loc(n);
            if loc(n) == Loc::Segment(Segment::Cs) {
                lemma_loc_injective(n, name::CS.0 as nat);
            }
            if loc(n) == Loc::Block(Reg::Rip) {
                lemma_loc_injective(n, name::RIP.0 as nat);
            }
        }
    }
    assert(a =~= s);
}

} // verus!
