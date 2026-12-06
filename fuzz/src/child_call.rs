// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `child-call` target: hv-vp's decoding of a child's TLFS hypercall and its return
//! (`hv_vp::child::call`), against an independent reading of the TLFS's calling convention and of
//! the input checks of OpenVMM's hypercall dispatcher, `hv1_hypercall` (docs/abi.md, "Handled
//! hypercalls"), on registers, an input page, and a word count from the fuzzer's input. Verus proves
//! the decoding against hv-spec's `abi::child`; this checks both against the convention. A run
//! checks:
//! - the control word, its call code and fast flag, and the input page's address: RCX and RDX in
//!   64-bit mode, and EDX:EAX and EBX:ECX outside it, from the low halves;
//! - a fast call's words: RDX, R8, and XMM0 to XMM5, low half first, or EBX:ECX and EDI:ESI;
//! - the checks before hv reads the input: a fast call's size, then the input page's room for the
//!   input and its alignment, with `hv1_hypercall`'s statuses;
//! - the input's words, from the registers or, little-endian, from the input page;
//! - the result value: the status in bits 15:0 and the reps in bits 43:32.

use arbitrary::Arbitrary;
use hv_vp::child::call::{
    CallRegs, call_code, control, fast_word, fast_words, input_gpa, input_span, is_fast, result,
    word,
};
use vstd::prelude::Ghost;

#[cfg(test)]
mod tests;

/// `HV_STATUS_INVALID_HYPERCALL_INPUT` and `HV_STATUS_INVALID_ALIGNMENT`.
const INVALID_INPUT: u16 = 3;
const INVALID_ALIGNMENT: u16 = 4;

/// The registers that a child's VMCALL passes, the words of input that its call takes, what hv
/// read of its input page, and the status and reps that hv returns.
#[derive(Arbitrary, Debug)]
pub struct Input {
    long_mode: bool,
    rax: u64,
    rbx: u64,
    rcx: u64,
    rdx: u64,
    rsi: u64,
    rdi: u64,
    r8: u64,
    xmm: [u128; 6],
    words: u16,
    page: Vec<u8>,
    status: u16,
    reps: u16,
}

/// Runs the decoding and the return on `input`, and checks them against the convention.
pub fn run(input: Input) {
    let r = CallRegs {
        long_mode: input.long_mode,
        rax: input.rax,
        rbx: input.rbx,
        rcx: input.rcx,
        rdx: input.rdx,
        rsi: input.rsi,
        rdi: input.rdi,
        r8: input.r8,
        xmm: input.xmm,
    };
    let g = Ghost::assume_new();
    let pair = |high: u64, low: u64| (high << 32) | (low & 0xffff_ffff);
    let (w, gpa, registers) = if r.long_mode {
        let halves = r.xmm.iter().flat_map(|x| [*x as u64, (x >> 64) as u64]);
        let registers: Vec<u64> = [r.rdx, r.r8].into_iter().chain(halves).collect();
        (r.rcx, r.rdx, registers)
    } else {
        let registers = vec![pair(r.rbx, r.rcx), pair(r.rdi, r.rsi)];
        (pair(r.rdx, r.rax), pair(r.rbx, r.rcx), registers)
    };
    assert_eq!(control(&r, g), w);
    assert_eq!(u64::from(call_code(&r, g)), w & 0xffff);
    let fast = w & (1 << 16) != 0;
    assert_eq!(is_fast(&r, g), fast);
    assert_eq!(input_gpa(&r, g), gpa);
    assert_eq!(fast_words(&r, g), registers.len() as u64);
    for (k, v) in registers.iter().enumerate() {
        assert_eq!(fast_word(&r, k as u64, g), *v, "fast word {k}");
    }

    let n = u64::from(input.words);
    let expected = if fast {
        if n > registers.len() as u64 {
            Err(INVALID_INPUT)
        } else {
            Ok(None)
        }
    } else if 8 * n > 4096 - gpa % 4096 {
        Err(INVALID_INPUT)
    } else if !gpa.is_multiple_of(8) {
        Err(INVALID_ALIGNMENT)
    } else {
        Ok(Some((gpa, 8 * n)))
    };
    let span = input_span(&r, n, g);
    assert_eq!(span, expected);
    match span {
        Ok(None) => {
            for k in 0..n {
                assert_eq!(word(&r, &[], k, g), registers[k as usize], "word {k}");
            }
        }
        Ok(Some((_, len))) => {
            let mut page = input.page;
            page.resize(len as usize, 0);
            for k in 0..n {
                let at = 8 * k as usize;
                let v = u64::from_le_bytes(page[at..at + 8].try_into().unwrap());
                assert_eq!(word(&r, &page, k, g), v, "word {k}");
            }
        }
        Err(_) => {}
    }

    let reps = input.reps & 0xfff;
    assert_eq!(
        result(input.status, reps),
        u64::from(input.status) | u64::from(reps) << 32
    );
}
