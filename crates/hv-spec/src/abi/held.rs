// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The events that hv holds for a stage A VP, as the VMM reads and writes them (hv-abi's
//! `HELD_EVENTS0` and `HELD_EVENTS1`): one bit per vector, in two registers of 128 bits, with the
//! NMI as vector 2, as hv-spec numbers it. The model keeps these events in `Vp::events`, so a VP's
//! `regs` never holds the two names: a read derives their values from the events (`read`), and a
//! write of one stands for the events that it leaves pending (`write`, `kept`), as the IRR's words
//! do in stage B (`abi::apic::set_irr`). A stage B VP has neither register.
use vstd::prelude::*;

use hv_abi_verus::register::held_events::RESERVED;
use hv_abi_verus::register::register_name as name;

use super::apic::pending;
use super::reg;
use super::registers::U128_RANGE;
use crate::prim::*;
use crate::state::{Event, IrqSource};

pub mod proofs;

verus! {

/// The two registers' names.
pub open spec fn names() -> Set<RegId> {
    set![reg(name::HELD_EVENTS0), reg(name::HELD_EVENTS1)]
}

/// The register that holds vector `v`, as its bit `v % 128`.
pub open spec fn name_of(v: nat) -> RegId {
    if v < 128 {
        reg(name::HELD_EVENTS0)
    } else {
        reg(name::HELD_EVENTS1)
    }
}

/// hv can hold an event with vector `v`: the NMI's, 2, or a fixed interrupt's, from 16 on. The
/// registers' other bits are reserved.
pub open spec fn holdable(v: nat) -> bool {
    v == 2 || 16 <= v < 256
}

/// Bit `k` of register value `value`.
pub open spec fn bit(value: u128, k: nat) -> bool {
    value & (1u128 << (k as u128)) != 0
}

/// Whether register `id`, one of the two, may hold `value`: 128 bits, with the first register's
/// reserved ones clear.
pub open spec fn valid(id: RegId, value: int) -> bool {
    &&& 0 <= value < U128_RANGE
    &&& id == reg(name::HELD_EVENTS0) ==> value as u128 & RESERVED == 0
}

/// The bits below `k` of the register that holds the vectors from `first` on, for a VP with
/// pending events `events`.
pub open spec fn bits(events: Set<Event>, first: nat, k: nat) -> u128
    decreases k,
{
    if k == 0 {
        0
    } else {
        let j = (k - 1) as nat;
        let low = bits(events, first, j);
        if holdable(first + j) && pending(events, first + j) {
            low | (1u128 << (j as u128))
        } else {
            low
        }
    }
}

/// The two registers of a VP with pending events `events`.
pub open spec fn registers(events: Set<Event>) -> Regs {
    map![
        reg(name::HELD_EVENTS0) => bits(events, 0, 128) as int,
        reg(name::HELD_EVENTS1) => bits(events, 128, 128) as int
    ]
}

/// What a read of names `ids` sees of a stage A VP whose pending events are `events`, and whose
/// other registers are `regs`: those, and the two registers if `ids` has one of them.
pub open spec fn read(regs: Regs, events: Set<Event>, ids: Set<RegId>) -> Regs {
    if ids.disjoint(names()) {
        regs
    } else {
        regs.union_prefer_right(registers(events))
    }
}

/// `regs` writes the register of vector `v`.
pub open spec fn writes(regs: Regs, v: nat) -> bool {
    v < 256 && regs.contains_key(name_of(v))
}

/// A stage A VP's pending events `events` once a set call writes `regs`: each of the two registers
/// that `regs` writes replaces the events with its vectors, from whatever source, with the VMM's.
/// A call that writes neither keeps them all.
pub open spec fn write(events: Set<Event>, regs: Regs) -> Set<Event> {
    if regs.dom().disjoint(names()) {
        events
    } else {
        events.filter(|e: Event| !writes(regs, e.vector)).union(
            Set::<nat>::range(0, 256).filter(
                |v: nat| writes(regs, v) && bit(regs[name_of(v)] as u128, v % 128),
            ).map_by(|v: nat| Event { source: IrqSource::Vmm, vector: v }, |e: Event| e.vector),
        )
    }
}

/// The registers of a stage A set call that the VP stores: all but the two, which stand for its
/// events (`write`).
pub open spec fn kept(regs: Regs) -> Regs {
    if regs.dom().disjoint(names()) {
        regs
    } else {
        regs.remove_keys(names())
    }
}

} // verus!
