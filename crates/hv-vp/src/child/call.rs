// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's TLFS hypercall that hv handles itself (docs/abi.md, "Handled hypercalls"): how hv reads
//! the call from the VP's registers, in the TLFS's 64-bit form, or in its 32-bit form outside
//! 64-bit mode, as hv-spec's `abi::child` defines them after OpenVMM's hypercall dispatcher,
//! `hv1_hypercall`. Nothing calls it until a fast path with hypercalls wires it into the run, so
//! only its tests exercise it until then.

use vstd::prelude::*;

use hv_abi_verus::tlfs::{FAST_PAIRS, FAST_PAIRS_32};
#[cfg(verus_only)]
use hv_spec::abi::child;
#[cfg(verus_only)]
use hv_spec::abi::fast;
use hv_spec::prim::Regs;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use proofs::{lemma_code, lemma_control, lemma_fast_word, lemma_pair};
#[cfg(verus_only)]
use spec::agrees;

verus! {

/// The registers that a child's VMCALL passes its call in, and whether the VP runs in 64-bit mode
/// (IA32_EFER.LMA and CS.L), which picks the form. The 64-bit form passes the control word in RCX,
/// the input page's address in RDX, and a fast call's input in RDX, R8, and XMM0 to XMM5. The
/// 32-bit form passes them in EDX:EAX, EBX:ECX, and EBX:ECX and EDI:ESI, the low halves of each
/// pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallRegs {
    pub long_mode: bool,
    pub rax: u64,
    pub rbx: u64,
    pub rcx: u64,
    pub rdx: u64,
    pub rsi: u64,
    pub rdi: u64,
    pub r8: u64,
    pub xmm: [u128; 6],
}

/// The 64-bit value that the 32-bit form passes in registers `high`:`low`: the low half of each.
fn pair(high: u64, low: u64) -> (v: u64)
    ensures
        v as nat == (high as nat % 0x1_0000_0000) * 0x1_0000_0000 + low as nat % 0x1_0000_0000,
{
    proof {
        lemma_pair(high, low);
    }
    ((high & 0xffff_ffff) << 32u64) | (low & 0xffff_ffff)
}

/// The call's control word: RCX, or EDX:EAX in the 32-bit form.
pub fn control(r: &CallRegs, Ghost(regs): Ghost<Regs>) -> (w: u64)
    requires
        agrees(*r, regs),
    ensures
        w as nat == child::control(regs),
{
    proof {
        lemma_control(*r, regs);
    }
    if r.long_mode {
        r.rcx
    } else {
        pair(r.rdx, r.rax)
    }
}

/// The call's TLFS call code: bits 15:0 of its control word.
pub fn call_code(r: &CallRegs, Ghost(regs): Ghost<Regs>) -> (c: u16)
    requires
        agrees(*r, regs),
    ensures
        c as nat == child::call_code(regs),
{
    let w = control(r, Ghost(regs));
    proof {
        lemma_code(w);
    }
    (w & 0xffff) as u16
}

/// The call is fast: it passes its input in registers, rather than in an input page.
pub fn is_fast(r: &CallRegs, Ghost(regs): Ghost<Regs>) -> (f: bool)
    requires
        agrees(*r, regs),
    ensures
        f == fast(child::control(regs)),
{
    let w = control(r, Ghost(regs));
    proof {
        lemma_code(w);
    }
    w & 0x1_0000 != 0
}

/// The guest-physical address of the call's input page: RDX, or EBX:ECX in the 32-bit form.
pub fn input_gpa(r: &CallRegs, Ghost(regs): Ghost<Regs>) -> (gpa: u64)
    requires
        agrees(*r, regs),
    ensures
        gpa as nat == child::input_gpa(regs),
{
    proof {
        lemma_control(*r, regs);
    }
    if r.long_mode {
        r.rdx
    } else {
        pair(r.rbx, r.rcx)
    }
}

/// The 8-byte words of input that a fast call can pass: two per register pair, 14 in the 64-bit
/// form and 2 in the 32-bit form.
pub fn fast_words(r: &CallRegs, Ghost(regs): Ghost<Regs>) -> (n: u64)
    requires
        agrees(*r, regs),
    ensures
        n as nat == child::fast_words(regs),
        n <= 14,
{
    if r.long_mode {
        2 * FAST_PAIRS as u64
    } else {
        2 * FAST_PAIRS_32 as u64
    }
}

/// Word `k` of a fast call's input: RDX, R8, and then XMM0 to XMM5, low half first, in the 64-bit
/// form; EBX:ECX and EDI:ESI in the 32-bit form.
pub fn fast_word(r: &CallRegs, k: u64, Ghost(regs): Ghost<Regs>) -> (w: u64)
    requires
        agrees(*r, regs),
        k < child::fast_words(regs),
    ensures
        w as nat == child::fast_word(regs, k as nat),
{
    proof {
        lemma_fast_word(*r, regs, k as nat);
    }
    if r.long_mode {
        if k == 0 {
            r.rdx
        } else if k == 1 {
            r.r8
        } else {
            let x = r.xmm[((k - 2) / 2) as usize];
            if (k - 2).is_multiple_of(2) {
                x as u64
            } else {
                (x >> 64u128) as u64
            }
        }
    } else if k == 0 {
        pair(r.rbx, r.rcx)
    } else {
        pair(r.rdi, r.rsi)
    }
}

} // verus!
