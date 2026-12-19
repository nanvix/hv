// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The bit-level facts that the events' code takes from hv-hwspec's formats, and what V10's run
//! path takes from the exit's events.

use hv_hwspec::svm::delivery::interrupt_shadow;
use hv_hwspec::svm::event::{event_error_code, event_ev, event_type, event_valid, event_vector};
use hv_virt::guest::spec::Guest;
use vstd::prelude::*;

use super::spec::exit_interrupted;
use crate::decode::Decoded;

verus! {

/// The event that an exit reports interrupted (`Block::note_exit`) is some exactly when its
/// EXITINTINFO's V is set, as hv-virt's `ExitInfo::interrupted` asks.
pub proof fn lemma_interrupted_iff_valid(
    g: Guest,
    entry_rip: u64,
    rip: u64,
    info: u64,
    insn: Option<Decoded>,
)
    ensures
        (exit_interrupted(g, entry_rip, rip, info, insn) is Some) == event_valid(info),
{
}

/// The fields of event field `e`, an EXITINTINFO or an EVENTINJ, in hv-hwspec's `svm::event`, as
/// the events' code reads them: V (bit 31), TYPE (bits 10:8), the vector (7:0), EV (bit 11), and
/// the error code (63:32).
pub proof fn lemma_fields(e: u64)
    ensures
        event_valid(e) == (e & 0x8000_0000 != 0),
        event_type(e) == (e >> 8) & 7,
        event_vector(e) == e & 0xff,
        event_ev(e) == (e & 0x800 != 0),
        event_error_code(e) == e >> 32,
{
    assert(e & (1u64 << 31u64) == e & 0x8000_0000u64) by (bit_vector);
    assert(e & (1u64 << 11u64) == e & 0x800u64) by (bit_vector);
    assert((e & ((u64::MAX >> 53u64) & (u64::MAX << 8u64))) >> 8u64 == (e >> 8u64) & 7u64)
        by (bit_vector);
    assert((e & ((u64::MAX >> 56u64) & (u64::MAX << 0u64))) >> 0u64 == e & 0xffu64) by (bit_vector);
    assert((e & ((u64::MAX >> 0u64) & (u64::MAX << 32u64))) >> 32u64 == e >> 32u64) by (bit_vector);
}

/// The interrupt shadow of interrupt-state word `s` (068h) is its bit 0.
pub proof fn lemma_shadow(s: u64)
    ensures
        interrupt_shadow(s) == (s & 1 != 0),
{
    assert(s & (1u64 << 0u64) == s & 1u64) by (bit_vector);
}

} // verus!
