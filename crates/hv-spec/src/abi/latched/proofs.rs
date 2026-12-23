// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about the register of a stage B VP's latched INIT and SIPI: it reads as a value that a
//! write takes (`lemma_read_valid`), and as it was written (`lemma_read_back`).
use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;

use super::*;
use crate::prim::Regs;

verus! {

/// The register's value for an INIT and a SIPI is valid, and sets those two.
pub proof fn lemma_value(init: bool, sipi: Option<nat>)
    requires
        sipi matches Some(vector) ==> vector < 0x100,
    ensures
        valid(value_of(init, sipi)),
        sets_init(value_of(init, sipi)) == init,
        sets_sipi(value_of(init, sipi)) == sipi,
{
}

/// The latches that events `events` hold, as `read` gives them: the register reads as a value that
/// a write takes, which sets the INIT if one is latched, and the SIPI, with its vector, if one is.
pub proof fn lemma_read_valid(events: Set<Event>)
    ensures
        valid(read(events)),
        sets_init(read(events)) == exists|e: Event| #[trigger] events.contains(e) && is_init(e),
        sets_sipi(read(events)) == if exists|e: Event| #[trigger] events.contains(e) && is_sipi(e) {
            Some(sipi_vector(events))
        } else {
            None
        },
{
    reveal(read);
    let init = exists|e: Event| #[trigger] events.contains(e) && is_init(e);
    if exists|e: Event| #[trigger] events.contains(e) && is_sipi(e) {
        lemma_value(init, Some(sipi_vector(events)));
    } else {
        lemma_value(init, None);
    }
}

/// The register reads as a set call of `regs` wrote it, if it wrote a valid value, and as before if
/// the call doesn't name it.
pub proof fn lemma_read_back(events: Set<Event>, regs: Regs)
    requires
        regs.contains_key(reg(name::LATCHED_INIT_SIPI)) ==> valid(
            regs[reg(name::LATCHED_INIT_SIPI)],
        ),
    ensures
        read(write(events, regs)) == if regs.contains_key(reg(name::LATCHED_INIT_SIPI)) {
            regs[reg(name::LATCHED_INIT_SIPI)]
        } else {
            read(events)
        },
{
    reveal(write);
    if regs.contains_key(reg(name::LATCHED_INIT_SIPI)) {
        let (after, value) = (write(events, regs), regs[reg(name::LATCHED_INIT_SIPI)]);
        lemma_read_valid(after);
        if sets_init(value) {
            assert(after.contains(Event { source: IrqSource::Vmm, vector: INIT_SIGNAL }));
        }
        if let Some(vector) = sets_sipi(value) {
            let sipi = Event { source: IrqSource::Vmm, vector: SIPI_SIGNAL + vector };
            assert(after.contains(sipi) && is_sipi(sipi));
        }
    }
}

/// A set call's registers `a` and `b` that write the same latches, or both none, leave the same
/// events.
pub proof fn lemma_same_write(events: Set<Event>, a: Regs, b: Regs)
    requires
        a.contains_key(reg(name::LATCHED_INIT_SIPI)) == b.contains_key(
            reg(name::LATCHED_INIT_SIPI),
        ),
        b.contains_key(reg(name::LATCHED_INIT_SIPI)) ==> a[reg(name::LATCHED_INIT_SIPI)] == b[reg(
            name::LATCHED_INIT_SIPI,
        )],
    ensures
        write(events, a) == write(events, b),
{
    reveal(write);
}

} // verus!
