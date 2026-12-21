// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The translation and event calls' inputs (class 3).
use vstd::prelude::*;

use hv_abi_verus::event::call_code::*;
use hv_abi_verus::event::{interrupt_control, interrupt_type, translate_flags};
use hv_hwspec::lapic::local::Pin;

use super::vp::{dirty_wf, has_run_page, vp_dirty};
use super::*;
use crate::hypercall::{InterruptKind, InterruptRequest};

verus! {

pub open spec fn interrupt_kind(t: u32) -> Option<InterruptKind> {
    if t == interrupt_type::FIXED.0 {
        Some(InterruptKind::Fixed)
    } else if t == interrupt_type::LOWEST_PRIORITY.0 {
        Some(InterruptKind::LowestPriority)
    } else if t == interrupt_type::NMI.0 {
        Some(InterruptKind::Nmi)
    } else if t == interrupt_type::LOCAL_INT0.0 {
        Some(InterruptKind::Lint { pin: Pin::Lint0 })
    } else if t == interrupt_type::LOCAL_INT1.0 {
        Some(InterruptKind::Lint { pin: Pin::Lint1 })
    } else {
        None
    }
}

/// The `0303h` input page: the partition and the request that it names. Unknown types, reserved
/// bits and a nonzero VTL are malformed; `input_valid` checks a recognized request.
pub open spec fn virtual_interrupt(p: Seq<u8>) -> Option<(PartitionId, InterruptRequest)> {
    let c = le_u64(p, 8);
    if c & interrupt_control::RESERVED != 0 || le_u32(p, 28) != 0 {
        None
    } else {
        match interrupt_kind((c & interrupt_control::TYPE) as u32) {
            None => None,
            Some(kind) => Some(
                (
                    le_u64(p, 0) as nat,
                    InterruptRequest {
                        kind,
                        dest: le_u64(p, 16),
                        logical: c & interrupt_control::LOGICAL_DESTINATION != 0,
                        vector: le_u32(p, 24) as nat,
                        level: c & interrupt_control::LEVEL_TRIGGERED != 0,
                    },
                ),
            ),
        }
    }
}

/// The form of translation or event call `code`, or `None` if no such call has that code.
pub open spec fn form(code: nat) -> Option<Form> {
    if code == value(TRANSLATE_GVA) {
        Some(Form::Simple { output: true })
    } else if code == value(ASSERT_INTERRUPT) {
        Some(Form::Simple { output: false })
    } else if code == value(ASSERT_VIRTUAL_INTERRUPT) {
        Some(Form::Simple { output: true })
    } else {
        None
    }
}

/// The translation or event call that the well-formed VMCALL with inputs `i` makes in state `s`.
/// A translation takes a guest-virtual page number and the checks; it walks with the register
/// page's dirty fields in place of hv's copy, so a reserved dirty bit fails it as it fails the calls
/// that read registers, and it reads the child's memory as `i.guest` holds it. An NMI has vector 2
/// in the model, as in the TLFS pending-interruption format. AssertVirtualInterrupt is the call that
/// its input page names (`virtual_interrupt`), and an input page that doesn't decode is an invalid
/// parameter.
pub open spec fn decode(s: State, i: Inputs) -> Hypercall {
    let p = i.page;
    let v = header_vp(p);
    if code(i.rcx) == value(TRANSLATE_GVA) {
        if le_u32(p, 12) != 0 || le_u64(p, 16) & translate_flags::RESERVED != 0 {
            invalid(i)
        } else if has_run_page(s, v) && !dirty_wf(i.registers) {
            invalid(i)
        } else {
            simple(
                Call::TranslateGva {
                    vp: v,
                    gva: le_u64(p, 24) as nat,
                    flags: le_u64(p, 16) as nat,
                    dirty: vp_dirty(s, i, v),
                    memory: i.guest,
                },
            )
        }
    } else if code(i.rcx) == value(ASSERT_VIRTUAL_INTERRUPT) {
        match virtual_interrupt(p) {
            Some((partition, q)) => simple(q.call(partition)),
            None => invalid(i),
        }
    } else {
        let kind = le_u32(p, 12);
        let vector = le_u32(p, 16) as nat;
        if le_u32(p, 20) != 0 {
            invalid(i)
        } else if kind == interrupt_type::FIXED.0 && 16 <= vector <= 255 {
            simple(Call::AssertInterrupt { vp: v, vector, level: false })
        } else if kind == interrupt_type::NMI.0 && vector == 0 {
            simple(Call::AssertInterrupt { vp: v, vector: 2, level: false })
        } else {
            invalid(i)
        }
    }
}

} // verus!

const _: () = {
    use core::mem::offset_of;
    use hv_abi_verus::event::{
        AssertInterruptInput, AssertVirtualInterruptInput, TranslateGvaInput,
    };

    assert!(offset_of!(TranslateGvaInput, vp) == 8);
    assert!(offset_of!(TranslateGvaInput, reserved) == 12);
    assert!(offset_of!(TranslateGvaInput, flags) == 16);
    assert!(offset_of!(TranslateGvaInput, gva_page) == 24);
    assert!(offset_of!(AssertInterruptInput, vp) == 8);
    assert!(offset_of!(AssertInterruptInput, kind) == 12);
    assert!(offset_of!(AssertInterruptInput, vector) == 16);
    assert!(offset_of!(AssertInterruptInput, reserved) == 20);
    assert!(offset_of!(AssertVirtualInterruptInput, partition) == 0);
    assert!(offset_of!(AssertVirtualInterruptInput, control) == 8);
    assert!(offset_of!(AssertVirtualInterruptInput, destination) == 16);
    assert!(offset_of!(AssertVirtualInterruptInput, vector) == 24);
    assert!(offset_of!(AssertVirtualInterruptInput, vtl) == 28);
    assert!(offset_of!(AssertVirtualInterruptInput, reserved) == 29);
};
