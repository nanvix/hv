// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The bit-level facts that the events' code takes from hv-hwspec's formats, and what V10's run
//! path takes from the exit's events.

use hv_hwspec::svm::delivery::interrupt_shadow;
use hv_hwspec::svm::event::{event_error_code, event_ev, event_type, event_valid, event_vector};
use hv_spec::exit as model;
use hv_virt::event::Injection;
use hv_virt::event::proofs::{lemma_encoded, lemma_vectored};
use hv_virt::event::spec::{cut_len, interruption, vectored};
use hv_virt::guest::spec::Guest;
use vstd::prelude::*;

use super::spec::{
    exit_interrupted, exit_vectoring, idt_vectoring, interrupted, soft, soft_len, untaken,
};
use crate::block::exit::spec::{report, vectors};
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

/// The event that EXITINTINFO `info` reports interrupted, as hv redelivers it (`spec::interrupted`),
/// is the one that its VMX form (`spec::idt_vectoring`) gives as VMX's IDT-vectoring information
/// (hv-virt's `event::spec::vectored`), with its error code and the length of the instruction
/// `insn` that raised a software event. So hv-spec's `exit::cut_short` of a report with those
/// fields is the event's redelivery (hv-virt's `event::proofs::lemma_vectored`).
pub proof fn lemma_interrupted_vectored(info: u64, insn: Option<Decoded>)
    ensures
        interrupted(info, insn) == vectored(
            idt_vectoring(info),
            event_error_code(info) as u32,
            soft_len(insn),
        ),
{
    lemma_fields(info);
    let v = idt_vectoring(info);
    let (kind, vector) = ((info >> 8u64) & 7, info & 0xff);
    if event_valid(info) {
        let k: u32 = if kind == 0 {
            0
        } else if kind == 2 {
            2
        } else if soft(info) {
            if kind == 4 {
                4
            } else {
                6
            }
        } else {
            3
        };
        let ev: u32 = if k == 3 && info & 0x800 != 0 {
            0x800
        } else {
            0
        };
        let x = vector as u32;
        assert(vector < 0x100) by (bit_vector)
            requires
                vector == info & 0xff,
        ;
        assert(v == 0x8000_0000u32 | ev | (k << 8u32) | x);
        assert(v & 0x8000_0000 != 0 && (v >> 8u32) & 7 == k && v & 0xff == x && (v & 0x800 != 0)
            == (ev != 0)) by (bit_vector)
            requires
                v == 0x8000_0000u32 | ev | (k << 8u32) | x,
                k < 8,
                x < 0x100,
                ev == 0 || ev == 0x800,
        ;
        assert((x & 0xff) as u8 == vector as u8) by (bit_vector)
            requires
                x == vector as u32,
                vector < 0x100,
        ;
    } else {
        assert(0u32 & 0x8000_0000 == 0) by (bit_vector);
    }
}

/// The IDT-vectoring information and error code of an exit's delivery cut short
/// (`spec::exit_vectoring`) report the event that the exit interrupted (`spec::exit_interrupted`;
/// `exit::spec::vectors`): the planned injection's own encoding gives it back if `untaken`
/// (hv-virt's `event::proofs::lemma_encoded`), and EXITINTINFO's VMX form does otherwise
/// (`lemma_interrupted_vectored`), with a software event's length as far as its pending
/// interruption holds it.
pub proof fn lemma_exit_vectoring(
    g: Guest,
    entry_rip: u64,
    rip: u64,
    info: u64,
    insn: Option<Decoded>,
)
    ensures
        vectors(
            exit_vectoring(g, entry_rip, rip, info),
            exit_interrupted(g, entry_rip, rip, info, insn),
        ),
{
    let (v, i) = (
        exit_vectoring(g, entry_rip, rip, info),
        exit_interrupted(g, entry_rip, rip, info, insn),
    );
    assert forall|len: u8|
        len <= 15 && (i matches Some(Injection::Software { .. }) ==> len == cut_len(
            i,
        )) implies model::cut_short(#[trigger] report(v, len)) == interruption(i) as int by {
        lemma_vectored(report(v, len), v.0, v.1, len);
        if untaken(g, entry_rip, rip, info) {
            lemma_encoded(i, len);
        } else {
            lemma_interrupted_vectored(info, insn);
        }
        if let Some(Injection::Software { insn_len, .. }) = i {
            assert(len & 0xf == insn_len & 0xf) by (bit_vector)
                requires
                    len == insn_len & 0xf,
            ;
        }
    }
}

} // verus!
