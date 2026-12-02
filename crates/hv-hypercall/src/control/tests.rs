// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::hypercall::{CallCode as C, Control};
use hv_abi_verus::memory::{
    DEPOSIT_MAX_REPS, MAP_GPA_MAX_REPS, QUERY_GPA_MAX_REPS, WITHDRAW_MAX_REPS,
};

use super::{Form, code, form, with_start};

fn rep(code: C, count: u16, start: u16) -> u64 {
    code.0 as u64 | (count as u64) << 32 | (start as u64) << 48
}

#[test]
fn knows_every_call() {
    let output = [
        C::CREATE_PARTITION,
        C::GET_PARTITION_PROPERTY,
        C::GET_VP_REGISTERS,
        C::GET_VP_STATE,
        C::TRANSLATE_GVA,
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
fn continues_from_a_rep_start_index() {
    let rcx = rep(C::MAP_GPA_PAGES, 9, 5) | Control::FAST;
    assert_eq!(code(rcx), C::MAP_GPA_PAGES.0);
    for start in [0, 7] {
        let next = rep(C::MAP_GPA_PAGES, 9, start) | Control::FAST;
        assert_eq!(with_start(rcx, start), next);
    }
}
