// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::vec::Vec;

use vstd::prelude::Ghost;

use super::flush::{Call, decode, span};
use super::*;
use hv_abi_verus::tlfs::{SPARSE_4K, flush_flags};

const FAST: u64 = 1 << 16;

/// The registers of a call in the 64-bit form, or in the 32-bit form, with distinct values in
/// every register, high halves included.
fn regs(long_mode: bool) -> CallRegs {
    CallRegs {
        long_mode,
        rax: 0xa0a0_a0a0_0000_0001,
        rbx: 0xb0b0_b0b0_2000_3000,
        rcx: 0xc0c0_c0c0_0004_0005,
        rdx: 0xd0d0_d0d0_0000_0006,
        rsi: 0x5151_5151_0000_0007,
        rdi: 0xd1d1_d1d1_0000_0008,
        r8: 0x8888_8888_8888_8888,
        xmm: core::array::from_fn(|k| (0x1111 * (k as u128 + 1)) << 64 | (k as u128 + 0x100)),
    }
}

#[test]
fn the_64_bit_form_passes_the_call_in_rcx_rdx_r8_and_xmm0_to_xmm5() {
    let r = regs(true);
    let g = Ghost::assume_new();
    assert_eq!(control(&r, g), r.rcx);
    assert_eq!(call_code(&r, g), 0x0005);
    assert!(!is_fast(&r, g));
    let mut fast = r;
    fast.rcx |= FAST;
    assert!(is_fast(&fast, g));
    assert_eq!(input_gpa(&r, g), r.rdx);
    assert_eq!(fast_words(&r, g), 14);
    let words: Vec<u64> = (0..14).map(|k| fast_word(&r, k, g)).collect();
    let mut expected = Vec::from([r.rdx, r.r8]);
    for k in 0..6 {
        expected.extend([0x100 + k, 0x1111 * (k + 1)]);
    }
    assert_eq!(words, expected, "XMM0 to XMM5, low half first");
}

#[test]
fn the_32_bit_form_passes_the_call_in_the_low_halves_of_register_pairs() {
    let r = regs(false);
    let g = Ghost::assume_new();
    assert_eq!(control(&r, g), 0x0000_0006_0000_0001, "EDX:EAX");
    assert_eq!(call_code(&r, g), 0x0001);
    assert!(!is_fast(&r, g));
    let mut fast = r;
    fast.rax |= FAST;
    assert!(is_fast(&fast, g), "EAX's bit 16");
    assert_eq!(input_gpa(&r, g), 0x2000_3000_0004_0005, "EBX:ECX");
    assert_eq!(fast_words(&r, g), 2);
    assert_eq!(fast_word(&r, 0, g), 0x2000_3000_0004_0005, "EBX:ECX");
    assert_eq!(fast_word(&r, 1, g), 0x0000_0008_0000_0007, "EDI:ESI");
}

#[test]
fn a_call_reads_its_words_from_its_registers_if_fast_and_from_its_input_otherwise() {
    let input: Vec<u8> = (0..24).collect();
    let mut r = regs(true);
    let g = Ghost::assume_new();
    assert_eq!(
        word(&r, &input, 2, g),
        0x1716_1514_1312_1110,
        "little-endian"
    );
    r.rcx |= FAST;
    assert!(is_fast(&r, g));
    assert_eq!(word(&r, &input, 1, g), r.r8);
}

#[test]
fn a_fast_call_passes_at_most_what_its_registers_hold() {
    let mut r = regs(true);
    r.rcx |= FAST;
    let g = Ghost::assume_new();
    assert_eq!(input_span(&r, 14, g), Ok(None));
    assert_eq!(
        input_span(&r, 15, g),
        Err(status::INVALID_HYPERCALL_INPUT.0)
    );
    let mut r = regs(false);
    r.rax |= FAST;
    assert_eq!(input_span(&r, 2, g), Ok(None));
    assert_eq!(input_span(&r, 3, g), Err(status::INVALID_HYPERCALL_INPUT.0));
}

#[test]
fn a_memory_call_needs_its_input_in_one_page_at_an_aligned_address() {
    let mut r = regs(true);
    let g = Ghost::assume_new();
    r.rdx = 0x5000 + 4096 - 24;
    assert_eq!(input_span(&r, 3, g), Ok(Some((r.rdx, 24))));
    assert_eq!(
        input_span(&r, 4, g),
        Err(status::INVALID_HYPERCALL_INPUT.0),
        "past the page"
    );
    r.rdx = 0x5004;
    assert_eq!(input_span(&r, 3, g), Err(status::INVALID_ALIGNMENT.0));
    assert_eq!(
        input_span(&r, 512, g),
        Err(status::INVALID_HYPERCALL_INPUT.0),
        "the room is checked before the alignment"
    );
}

/// A 64-bit memory-form call with code `code` and its control word's other fields `fields`, its
/// input at 0x5000.
fn flush(code: u64, fields: u64) -> CallRegs {
    CallRegs {
        rcx: code | fields,
        rdx: 0x5000,
        ..regs(true)
    }
}

/// The control word's rep count `count` and rep start index `start`.
fn reps(count: u64, start: u64) -> u64 {
    count << 32 | start << 48
}

/// A flush's input: its address space, `flags`, and processor `mask`, then `rest`.
fn input(flags: u64, mask: u64, rest: &[u64]) -> Vec<u8> {
    [0x1000, flags, mask]
        .iter()
        .chain(rest)
        .flat_map(|w| w.to_le_bytes())
        .collect()
}

fn failed(status: hv_abi_verus::hypercall::Status, reps: u16) -> Call {
    Call::Failed {
        status: status.0,
        reps,
    }
}

#[test]
fn a_call_that_is_no_flush_fails_with_invalid_hypercall_code() {
    let g = Ghost::assume_new();
    assert_eq!(
        span(&flush(0x0005, 0), g),
        Err(failed(status::INVALID_HYPERCALL_CODE, 0))
    );
}

#[test]
fn a_space_flush_reads_three_words_and_flushes_its_mask_or_all_processors() {
    let g = Ghost::assume_new();
    let r = flush(0x0002, 0);
    assert_eq!(span(&r, g), Ok(Some((0x5000, 24))));
    let mask = 1 << 63 | 0b101;
    assert_eq!(
        decode(&r, &input(0, mask, &[]), g),
        Call::Flush {
            targets: [mask, 0, 0, 0],
            all: false,
            reps: 0
        }
    );
    let flags = flush_flags::ALL_PROCESSORS
        | flush_flags::NON_GLOBAL_MAPPINGS_ONLY
        | flush_flags::USE_TARGET_VTL
        | flush_flags::TARGET_VTL_0;
    assert_eq!(
        decode(&r, &input(flags, 0, &[]), g),
        Call::Flush {
            targets: [0; 4],
            all: true,
            reps: 0
        }
    );
}

#[test]
fn a_list_flush_reads_a_word_per_rep_and_completes_them_all() {
    let g = Ghost::assume_new();
    let r = flush(0x0003, reps(2, 1));
    assert_eq!(span(&r, g), Ok(Some((0x5000, 40))));
    assert_eq!(
        decode(&r, &input(0, 0b10, &[0x7000, 0x8000]), g),
        Call::Flush {
            targets: [0b10, 0, 0, 0],
            all: false,
            reps: 2
        }
    );
}

#[test]
fn a_flush_with_a_malformed_control_word_fails_with_invalid_hypercall_input() {
    let g = Ghost::assume_new();
    for r in [
        flush(0x0003, reps(0, 0)),
        flush(0x0003, reps(2, 2)),
        flush(0x0002, reps(1, 0)),
        flush(0x0002, reps(0, 1)),
        flush(0x0002, 1 << 17),
        flush(0x0003, reps(1, 0) | 1 << 17),
    ] {
        assert_eq!(
            span(&r, g),
            Err(failed(status::INVALID_HYPERCALL_INPUT, 0)),
            "{:#x}",
            r.rcx
        );
    }
}

#[test]
fn an_ex_flush_reads_its_header_with_the_set_and_its_variable_header() {
    let g = Ghost::assume_new();
    assert_eq!(span(&flush(0x0013, 2 << 17), g), Ok(Some((0x5000, 48))));
    assert_eq!(
        span(&flush(0x0014, 1 << 17 | reps(3, 0)), g),
        Ok(Some((0x5000, 64)))
    );
}

#[test]
fn a_flush_with_a_refused_flag_fails_with_invalid_parameter_at_its_start_index() {
    let g = Ghost::assume_new();
    let r = flush(0x0003, reps(3, 2));
    for flag in [flush_flags::TARGET_VTL_1, 1 << 5, 1 << 63] {
        assert_eq!(
            decode(&r, &input(flag, 1, &[0, 0, 0]), g),
            failed(status::INVALID_PARAMETER, 2),
            "{flag:#x}"
        );
    }
}

#[test]
fn a_fast_flush_passes_its_words_in_registers_and_at_most_what_they_hold() {
    let g = Ghost::assume_new();
    let mut r = flush(0x0002, FAST);
    r.r8 = flush_flags::ALL_PROCESSORS;
    r.xmm[0] = 0x9;
    assert_eq!(span(&r, g), Ok(None));
    assert_eq!(
        decode(&r, &[], g),
        Call::Flush {
            targets: [0x9, 0, 0, 0],
            all: true,
            reps: 0
        }
    );
    assert_eq!(span(&flush(0x0003, FAST | reps(11, 0)), g), Ok(None));
    assert_eq!(
        span(&flush(0x0003, FAST | reps(12, 0)), g),
        Err(failed(status::INVALID_HYPERCALL_INPUT, 0)),
        "15 words"
    );
    let mut r = regs(false);
    r.rax = 0x0002 | FAST;
    r.rdx = 0;
    assert_eq!(
        span(&r, g),
        Err(failed(status::INVALID_HYPERCALL_INPUT, 0)),
        "the 32-bit form's 2 words"
    );
}

#[test]
fn an_ex_flush_takes_each_bank_that_its_set_has_from_the_variable_header_in_order() {
    let g = Ghost::assume_new();
    let r = flush(0x0013, 2 << 17);
    assert_eq!(span(&r, g), Ok(Some((0x5000, 48))));
    assert_eq!(
        decode(&r, &input(0, SPARSE_4K, &[0b101, 0x81, 1 << 63]), g),
        Call::Flush {
            targets: [0x81, 0, 1 << 63, 0],
            all: false,
            reps: 0
        },
        "banks 0 and 2"
    );
    assert_eq!(
        decode(&r, &input(0, SPARSE_4K, &[0b1_1000, 0x2, 0x4]), g),
        Call::Flush {
            targets: [0, 0, 0, 0x2],
            all: false,
            reps: 0
        },
        "bank 4's VPs, from index 256 up, can't exist"
    );
    let r = flush(0x0014, 1 << 17 | reps(2, 1));
    assert_eq!(
        decode(&r, &input(0, SPARSE_4K, &[0b10, 0x8, 0x7000, 0x8000]), g),
        Call::Flush {
            targets: [0, 0x8, 0, 0],
            all: false,
            reps: 2
        }
    );
}

#[test]
fn an_ex_flush_whose_set_isnt_sparse_or_doesnt_match_its_header_fails_with_invalid_parameter() {
    let g = Ghost::assume_new();
    let r = flush(0x0014, 1 << 17 | reps(3, 2));
    for (format, banks) in [(1, 0b1), (SPARSE_4K, 0b11), (SPARSE_4K, 0)] {
        assert_eq!(
            decode(&r, &input(0, format, &[banks, 1, 0, 0, 0]), g),
            failed(status::INVALID_PARAMETER, 2),
            "{format} {banks:#b}"
        );
    }
}

#[test]
fn a_fast_ex_flush_passes_its_set_in_xmm_registers() {
    let g = Ghost::assume_new();
    let mut r = flush(0x0013, FAST | 1 << 17);
    r.r8 = 0;
    r.xmm[0] = 0b100 << 64 | SPARSE_4K as u128;
    r.xmm[1] = 0x30;
    assert_eq!(span(&r, g), Ok(None));
    assert_eq!(
        decode(&r, &[], g),
        Call::Flush {
            targets: [0, 0, 0x30, 0],
            all: false,
            reps: 0
        }
    );
}
