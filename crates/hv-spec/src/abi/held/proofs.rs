// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about the registers of the events that hv holds for a stage A VP: each bit says whether
//! an event with its vector is pending (`lemma_bits`), a value that was read may be written
//! (`lemma_read_valid`), and the registers read as they were written (`lemma_read_back`). So a VMM
//! that saves them and writes them back restores the events' vectors.
use vstd::prelude::*;

use hv_abi_verus::register::held_events::RESERVED;

use super::*;
use crate::abi::decode::vp::known_register;
use crate::abi::xsave::XSAVE_REST;
use crate::hypercall::vp::page_registers;

verus! {

/// No register that a call takes today, nor `XSAVE_REST`, has one of the two names.
pub proof fn lemma_apart()
    ensures
        forall|n: RegId|
            #![trigger names().contains(n)]
            known_register(n) || page_registers().contains(n) || n == XSAVE_REST
                ==> !names().contains(n),
{
}

/// The bits of a `u128` below bit `k`.
spec fn low(k: u128) -> u128 {
    !(0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128 << k)
}

/// Setting bit `a` of a value sets that bit, and keeps the others.
proof fn lemma_set_bit(x: u128, a: u128, b: u128)
    requires
        a < 128,
        b < 128,
    ensures
        ((x | (1u128 << a)) & (1u128 << b) != 0) <==> (x & (1u128 << b) != 0 || a == b),
{
    assert(((x | (1u128 << a)) & (1u128 << b) != 0) <==> (x & (1u128 << b) != 0 || a == b))
        by (bit_vector)
        requires
            a < 128,
            b < 128,
    ;
}

/// Bit `j` of the register that holds the vectors from `first` on, up to its bit `k`, says whether
/// an event with vector `first + j` is pending that hv can hold.
pub proof fn lemma_bits(events: Set<Event>, first: nat, k: nat)
    requires
        k <= 128,
    ensures
        forall|j: nat|
            j < 128 ==> (#[trigger] bit(bits(events, first, k), j) <==> j < k && holdable(first + j)
                && pending(events, first + j)),
    decreases k,
{
    if k == 0 {
        assert forall|j: nat| j < 128 implies !#[trigger] bit(bits(events, first, 0), j) by {
            let b = j as u128;
            assert(0u128 & (1u128 << b) == 0) by (bit_vector);
        }
    } else {
        let i = (k - 1) as nat;
        lemma_bits(events, first, i);
        assert forall|j: nat| j < 128 implies (#[trigger] bit(bits(events, first, k), j) <==> j < k
            && holdable(first + j) && pending(events, first + j)) by {
            assert(bit(bits(events, first, i), j) <==> j < i && holdable(first + j) && pending(
                events,
                first + j,
            ));
            lemma_set_bit(bits(events, first, i), i as u128, j as u128);
        }
    }
}

/// Two values with the same bits below bit `k` agree there.
proof fn lemma_low(a: u128, b: u128, k: nat)
    requires
        k <= 128,
        forall|j: nat| j < k ==> #[trigger] bit(a, j) == bit(b, j),
    ensures
        a & low(k as u128) == b & low(k as u128),
    decreases k,
{
    if k == 0 {
        assert(a & !(0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128 << 0u128) == b & !(
        0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128 << 0u128)) by (bit_vector);
    } else {
        let i = (k - 1) as u128;
        let n = k as u128;
        lemma_low(a, b, (k - 1) as nat);
        assert(bit(a, (k - 1) as nat) == bit(b, (k - 1) as nat));
        assert(a & !(0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128 << n) == b & !(
        0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128 << n)) by (bit_vector)
            requires
                i < 128,
                n == add(i, 1),
                a & !(0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128 << i) == b & !(
                0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128 << i),
                (a & (1u128 << i) != 0) == (b & (1u128 << i) != 0),
        ;
    }
}

/// Values with the same bits are the same.
pub proof fn lemma_same_bits(a: u128, b: u128)
    requires
        forall|j: nat| j < 128 ==> #[trigger] bit(a, j) == bit(b, j),
    ensures
        a == b,
{
    lemma_low(a, b, 128);
    let n = 128u128;
    assert(a == b) by (bit_vector)
        requires
            n == 128,
            a & !(0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128 << n) == b & !(
            0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128 << n),
    ;
}

/// A value of the first register without its reserved bits has a bit only for a vector that hv can
/// hold.
proof fn lemma_reserved(value: u128, k: nat)
    requires
        value & RESERVED == 0,
        k < 128,
        bit(value, k),
    ensures
        holdable(k),
{
    let b = k as u128;
    assert(b == 2 || 16 <= b) by (bit_vector)
        requires
            value & 0xfffb == 0,
            b < 128,
            value & (1u128 << b) != 0,
    ;
}

/// The two registers read as values that a write takes (`valid`).
pub proof fn lemma_read_valid(events: Set<Event>, id: RegId)
    requires
        names().contains(id),
    ensures
        valid(id, registers(events)[id]),
{
    if id == reg(name::HELD_EVENTS0) {
        let value = bits(events, 0, 128);
        lemma_bits(events, 0, 128);
        assert forall|j: nat| j < 128 implies #[trigger] bit(value & RESERVED, j) == bit(0, j) by {
            let b = j as u128;
            assert(0u128 & (1u128 << b) == 0) by (bit_vector);
            assert((value & 0xfffb) & (1u128 << b) != 0 ==> value & (1u128 << b) != 0 && b < 16 && b
                != 2) by (bit_vector)
                requires
                    b < 128,
            ;
            assert(bit(value, j) ==> holdable(j));
        }
        lemma_same_bits(value & RESERVED, 0);
    }
}

/// An event with vector `v` is pending after a stage A set call of `regs` exactly if the call
/// writes the vector's register and sets its bit there, or it doesn't write that register and one
/// was pending before.
pub proof fn lemma_write(events: Set<Event>, regs: Regs, v: nat)
    requires
        v < 256,
    ensures
        pending(write(events, regs), v) <==> if regs.contains_key(name_of(v)) {
            bit(regs[name_of(v)] as u128, v % 128)
        } else {
            pending(events, v)
        },
{
    broadcast use vstd::set::Set::lemma_map_by_contains;

    let after = write(events, regs);
    assert(names().contains(name_of(v)));
    if regs.contains_key(name_of(v)) {
        let e = Event { source: IrqSource::Vmm, vector: v };
        assert(!regs.dom().disjoint(names())) by {
            assert(regs.dom().contains(name_of(v)));
        }
        if bit(regs[name_of(v)] as u128, v % 128) {
            assert(after.contains(e));
        }
    } else if pending(events, v) {
        let e = choose|e: Event| #[trigger] events.contains(e) && e.vector == v;
        assert(after.contains(e));
    }
}

/// A set call's registers `a` and `b` that agree on the two registers leave the same events.
pub proof fn lemma_same_write(events: Set<Event>, a: Regs, b: Regs)
    requires
        forall|n: RegId| #[trigger]
            names().contains(n) ==> a.contains_key(n) == b.contains_key(n) && (a.contains_key(n)
                ==> a[n] == b[n]),
    ensures
        write(events, a) == write(events, b),
{
    broadcast use vstd::set::Set::lemma_map_by_contains;

    let (n0, n1) = (reg(name::HELD_EVENTS0), reg(name::HELD_EVENTS1));
    assert(names().contains(n0) && names().contains(n1));
    assert(a.dom().disjoint(names()) == !(a.contains_key(n0) || a.contains_key(n1)));
    assert(b.dom().disjoint(names()) == !(b.contains_key(n0) || b.contains_key(n1)));
    if !a.dom().disjoint(names()) {
        assert forall|v: nat| #[trigger]
            writes(a, v) == writes(b, v) && (writes(a, v) ==> a[name_of(v)] == b[name_of(v)]) by {
            assert(names().contains(name_of(v)));
        }
        assert(write(events, a) =~= write(events, b));
    }
}

/// The two registers read as a stage A set call of `regs` wrote them, if it wrote valid values
/// (`valid`), and one that the call doesn't write reads as before.
pub proof fn lemma_read_back(events: Set<Event>, regs: Regs, id: RegId)
    requires
        names().contains(id),
        regs.contains_key(id) ==> valid(id, regs[id]),
    ensures
        registers(write(events, regs))[id] == if regs.contains_key(id) {
            regs[id]
        } else {
            registers(events)[id]
        },
{
    let after = write(events, regs);
    let first: nat = if id == reg(name::HELD_EVENTS0) {
        0
    } else {
        128
    };
    lemma_bits(after, first, 128);
    lemma_bits(events, first, 128);
    let value = bits(after, first, 128);
    let want = if regs.contains_key(id) {
        regs[id] as u128
    } else {
        bits(events, first, 128)
    };
    assert forall|j: nat| j < 128 implies #[trigger] bit(value, j) == bit(want, j) by {
        let v = first + j;
        if holdable(v) {
            assert(name_of(v) == id && v % 128 == j);
            lemma_write(events, regs, v);
        } else if regs.contains_key(id) && bit(want, j) {
            lemma_reserved(want, j);
        }
    }
    lemma_same_bits(value, want);
}

} // verus!
