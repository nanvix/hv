// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::hypercall::{CallCode as C, Control, Status};
use hv_abi_verus::memory::{
    DEPOSIT_MAX_REPS, MAP_GPA_MAX_REPS, QUERY_GPA_MAX_REPS, WITHDRAW_MAX_REPS,
};

use super::{Decoded, Form, Malformed, code, decode, form, with_start};

const P: u64 = 0x1000;

fn simple(code: C) -> u64 {
    code.0 as u64
}

fn fast(code: C) -> u64 {
    Control::fast(code).0
}

fn rep(code: C, count: u16, start: u16) -> u64 {
    code.0 as u64 | (count as u64) << 32 | (start as u64) << 48
}

fn decodes(rcx: u64, rdx: u64, r8: u64, form: Form, count: u16, start: u16) {
    let code = rcx as u16;
    let d = Decoded {
        code,
        form,
        count,
        start,
    };
    assert_eq!(decode(rcx, rdx, r8), Ok(d), "RCX {rcx:#x}");
}

fn fails(rcx: u64, rdx: u64, r8: u64, status: Status, reps: u16) {
    let r = decode(rcx, rdx, r8);
    assert_eq!(
        r,
        Err(Malformed { status, reps }),
        "RCX {rcx:#x}, RDX {rdx:#x}, R8 {r8:#x}"
    );
}

#[test]
fn decodes_each_form() {
    let (output, unmap) = (Form::Simple { output: true }, form(0x104).unwrap());
    decodes(simple(C::CREATE_PARTITION), P, 2 * P, output, 0, 0);
    decodes(fast(C::DELETE_PARTITION), 7, 3, Form::Fast, 0, 0);
    decodes(rep(C::UNMAP_GPA_PAGES, 4095, 4094), P, 0, unmap, 4095, 4094);
    // A call without an output page ignores R8, and a fast call RDX and R8.
    assert!(decode(simple(C::SET_VP_STATE), P, 3).is_ok());
    assert!(decode(rep(C::MAP_GPA_PAGES, 2, 0), 5 * P, 5 * P).is_ok());
    assert!(decode(fast(C::DISPATCH_VP), 1, 3).is_ok());
    assert!(decode(rep(C::DEPOSIT_MEMORY, DEPOSIT_MAX_REPS, 0), P, 0).is_ok());
    assert!(decode(rep(C::QUERY_GPA_PAGES, 3, 2), P, 2 * P).is_ok());
}

#[test]
fn rejects_malformed_control_words() {
    let input = Status::INVALID_HYPERCALL_INPUT;
    for bit in [17, 31, 44, 47, 60, 63] {
        fails(simple(C::CREATE_PARTITION) | 1 << bit, P, 2 * P, input, 0);
        fails(rep(C::MAP_GPA_PAGES, 9, 5) | 1 << bit, P, 0, input, 5);
    }
    for code in [
        0x0000, 0x0006, 0x0100, 0x0107, 0x0208, 0x0304, 0x0405, 0x0503, 0xffff,
    ] {
        assert_eq!(form(code), None);
        fails(
            code as u64 | 3 << 48,
            P,
            2 * P,
            Status::INVALID_HYPERCALL_CODE,
            0,
        );
    }
    // A fast flag that doesn't match the call, or rep fields in a call that isn't a rep call.
    fails(fast(C::STATS), P, 2 * P, input, 0);
    fails(simple(C::FINALIZE_PARTITION), 1, 0, input, 0);
    fails(rep(C::LOG_READ, 1, 0), P, 2 * P, input, 0);
    fails(rep(C::DELETE_VP, 0, 1) | Control::FAST, 1, 0, input, 0);
    fails(rep(C::DEPOSIT_MEMORY, 4, 2) | Control::FAST, P, 0, input, 2);
    // A rep count of zero, above the call's limit, or not above the rep start index.
    fails(rep(C::DEPOSIT_MEMORY, 0, 0), P, 0, input, 0);
    fails(
        rep(C::DEPOSIT_MEMORY, DEPOSIT_MAX_REPS + 1, 0),
        P,
        0,
        input,
        0,
    );
    fails(rep(C::QUERY_GPA_PAGES, 3, 3), P, 2 * P, input, 3);
    fails(rep(C::QUERY_GPA_PAGES, 3, 4), P, 2 * P, input, 4);
}

#[test]
fn rejects_misaligned_or_shared_pages() {
    let (alignment, parameter) = (Status::INVALID_ALIGNMENT, Status::INVALID_PARAMETER);
    fails(simple(C::STATS), P + 8, 2 * P, alignment, 0);
    fails(simple(C::STATS), P, 2 * P - 1, alignment, 0);
    fails(
        rep(C::WITHDRAW_MEMORY, 8, 6),
        P,
        2 * P + 0x800,
        alignment,
        6,
    );
    fails(simple(C::GET_VP_STATE), P, P, parameter, 0);
    fails(rep(C::QUERY_GPA_PAGES, 2, 1), 4 * P, 4 * P, parameter, 1);
}

#[test]
fn knows_every_call() {
    let output = [
        C::CREATE_PARTITION,
        C::GET_PARTITION_PROPERTY,
        C::GET_VP_REGISTERS,
        C::GET_VP_STATE,
        C::TRANSLATE_GVA,
        C::ASSERT_VIRTUAL_INTERRUPT,
        C::GET_SUPPORTED_CPUID,
        C::LOG_READ,
        C::STATS,
    ];
    let no_output = [
        C::SET_PARTITION_PROPERTY,
        C::CREATE_VP,
        C::SET_VP_REGISTERS,
        C::SET_VP_STATE,
        C::ASSERT_INTERRUPT,
        C::SET_VP_CPUID,
        C::SET_MSR_POLICY,
        C::SET_HYPERCALL_POLICY,
    ];
    for (codes, output) in [(&output[..], true), (&no_output[..], false)] {
        for code in codes {
            assert_eq!(form(code.0), Some(Form::Simple { output }));
        }
    }
    for code in [
        C::DELETE_PARTITION,
        C::FINALIZE_PARTITION,
        C::DELETE_VP,
        C::DISPATCH_VP,
    ] {
        assert_eq!(form(code.0), Some(Form::Fast));
    }
    let reps = |max, header, element, output| {
        Some(Form::Rep {
            max,
            header,
            element,
            output,
        })
    };
    let max = Control::MAX_REPS;
    assert_eq!(
        form(C::DEPOSIT_MEMORY.0),
        reps(DEPOSIT_MAX_REPS, 8, true, false)
    );
    assert_eq!(
        form(C::WITHDRAW_MEMORY.0),
        reps(WITHDRAW_MAX_REPS, 8, false, true)
    );
    assert_eq!(
        form(C::MAP_GPA_PAGES.0),
        reps(MAP_GPA_MAX_REPS, 24, true, false)
    );
    assert_eq!(form(C::UNMAP_GPA_PAGES.0), reps(max, 24, false, false));
    assert_eq!(form(C::PROTECT_GPA_PAGES.0), reps(max, 24, false, false));
    assert_eq!(
        form(C::QUERY_GPA_PAGES.0),
        reps(QUERY_GPA_MAX_REPS, 24, false, true)
    );
}

#[test]
fn serves_exactly_the_calls_that_hv_abi_lists() {
    for code in 0..=u16::MAX {
        let listed = C::CALLS.iter().any(|call| call.0 == code);
        assert_eq!(form(code).is_some(), listed, "code {code:#06x}");
    }
}

#[test]
fn continues_from_a_rep_start_index() {
    let rcx = rep(C::MAP_GPA_PAGES, 9, 5) | Control::FAST;
    assert_eq!(code(rcx), C::MAP_GPA_PAGES.0);
    for start in [0, 7] {
        let next = rep(C::MAP_GPA_PAGES, 9, start) | Control::FAST;
        assert_eq!(with_start(rcx, start), next);
    }
}
