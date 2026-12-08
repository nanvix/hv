// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The translation and event calls' inputs (class 3).
use vstd::prelude::*;

use hv_abi_verus::event::call_code::*;
use hv_abi_verus::event::{interrupt_type, translate_flags};

use super::vp::{dirty_wf, has_run_page, vp_dirty};
use super::*;

verus! {

/// The form of translation or event call `code`, or `None` if no such call has that code.
pub open spec fn form(code: nat) -> Option<Form> {
    if code == value(TRANSLATE_GVA) {
        Some(Form::Simple { output: true })
    } else if code == value(ASSERT_INTERRUPT) {
        Some(Form::Simple { output: false })
    } else {
        None
    }
}

/// The translation or event call that the well-formed VMCALL with inputs `i` makes in state `s`.
/// A translation takes a guest-virtual page number and the checks; it walks with the register
/// page's dirty fields in place of hv's copy, so a reserved dirty bit fails it as it fails the calls
/// that read registers, and it reads the child's memory as `i.guest` holds it. An NMI has vector 2
/// in the model, as in the TLFS pending-interruption format.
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
    use hv_abi_verus::event::{AssertInterruptInput, TranslateGvaInput};

    assert!(offset_of!(TranslateGvaInput, vp) == 8);
    assert!(offset_of!(TranslateGvaInput, reserved) == 12);
    assert!(offset_of!(TranslateGvaInput, flags) == 16);
    assert!(offset_of!(TranslateGvaInput, gva_page) == 24);
    assert!(offset_of!(AssertInterruptInput, vp) == 8);
    assert!(offset_of!(AssertInterruptInput, kind) == 12);
    assert!(offset_of!(AssertInterruptInput, vector) == 16);
    assert!(offset_of!(AssertInterruptInput, reserved) == 20);
};
