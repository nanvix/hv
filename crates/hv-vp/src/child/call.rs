// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's TLFS hypercall that hv handles itself (docs/abi.md, "Handled hypercalls"): how hv reads
//! the call from the VP's registers and from its input page, in the TLFS's 64-bit form, or in its
//! 32-bit form outside 64-bit mode, and how it returns from the call, as hv-spec's `abi::child`
//! defines them after OpenVMM's hypercall dispatcher, `hv1_hypercall`. The run calls it for a call
//! that the partition's hypercall policy lists (`child::fast`): fast path 1's flush calls.

use vstd::prelude::*;

use hv_abi_verus::hypercall::status;
use hv_abi_verus::tlfs::{FAST_PAIRS, FAST_PAIRS_32};
#[cfg(verus_only)]
use hv_spec::abi::child;
#[cfg(verus_only)]
use hv_spec::abi::decode::{le_u16, le_u32, le_u64};
#[cfg(verus_only)]
use hv_spec::abi::fast;
use hv_spec::prim::Regs;
use hv_virt::block::ControlBlock;
#[cfg(verus_keep_ghost)]
use hv_virt::caps::Caps;
use hv_virt::guest::{Reg, Segment};

#[cfg(verus_keep_ghost)]
use crate::record::spec::ready;
use crate::root::complete;
#[cfg(verus_keep_ghost)]
use crate::root::spec::{completed, long_mode};

pub mod flush;
#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use proofs::{
    lemma_code, lemma_control, lemma_fast_word, lemma_input, lemma_model, lemma_pair, lemma_result,
};
#[cfg(verus_only)]
use spec::{agrees, model, of_guest, result_value, with_result};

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

/// The registers that the child's VMCALL in `block` passes its call in (`spec::of_guest`), with
/// XMM0 to XMM5 `xmm`, which the CPU holds while the VP runs.
pub fn call_regs<B: ControlBlock>(block: &B, xmm: [u128; 6]) -> (r: CallRegs)
    ensures
        r == of_guest(block.guest(), xmm),
        agrees(r, model(r)),
{
    let efer = block.reg(Reg::Efer);
    let cs = block.reg(Reg::Attributes(Segment::Cs));
    let r = CallRegs {
        long_mode: efer & 0x400 != 0 && cs & 0x2000 != 0,
        rax: block.reg(Reg::Gpr(0)),
        rbx: block.reg(Reg::Gpr(3)),
        rcx: block.reg(Reg::Gpr(1)),
        rdx: block.reg(Reg::Gpr(2)),
        rsi: block.reg(Reg::Gpr(6)),
        rdi: block.reg(Reg::Gpr(7)),
        r8: block.reg(Reg::Gpr(8)),
        xmm,
    };
    proof {
        lemma_model(r);
    }
    r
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
/// form and 2 in the 32-bit form. The 64-bit form takes XMM0 to XMM5 for every fast call, as
/// hv-spec's `fast_words` does, though the TLFS offers them only where CPUID 4000_0003h's EDX bit 4
/// says so.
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

/// The little-endian `u16` at `b[off..off + 2]`.
fn read_u16(b: &[u8], off: usize) -> (v: u16)
    requires
        off + 2 <= b.len(),
    ensures
        v == le_u16(b@, off as int),
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

/// The little-endian `u32` at `b[off..off + 4]`.
fn read_u32(b: &[u8], off: usize) -> (v: u32)
    requires
        off + 4 <= b.len(),
    ensures
        v == le_u32(b@, off as int),
{
    (read_u16(b, off) as u32) | ((read_u16(b, off + 2) as u32) << 16)
}

/// The little-endian `u64` at `b[off..off + 8]`.
fn read_u64(b: &[u8], off: usize) -> (v: u64)
    requires
        off + 8 <= b.len(),
    ensures
        v == le_u64(b@, off as int),
{
    (read_u32(b, off) as u64) | ((read_u32(b, off + 4) as u64) << 32)
}

/// Word `k` of the call's input: in its registers if the call is fast, and otherwise in `input`,
/// what hv read from the input page.
pub fn word(r: &CallRegs, input: &[u8], k: u64, Ghost(regs): Ghost<Regs>) -> (w: u64)
    requires
        agrees(*r, regs),
        fast(child::control(regs)) ==> k < child::fast_words(regs),
        !fast(child::control(regs)) ==> 8 * k + 8 <= input.len(),
    ensures
        w == child::word(regs, input@, k as nat),
{
    if is_fast(r, Ghost(regs)) {
        fast_word(r, k, Ghost(regs))
    } else {
        read_u64(input, (8 * k) as usize)
    }
}

/// Where the input of a call of `n` words is, if the generic input checks before hv reads it
/// pass (hv-spec's `input_failure`): nowhere for a fast call, which passes it in registers, and
/// otherwise the guest-physical address and the length of the bytes to read from the input page.
/// Otherwise, the status with which the call fails: a fast call's size, the input page's room for
/// the input, and its alignment, in `hv1_hypercall`'s order. A memory call whose input hv then
/// can't read fails with `INVALID_HYPERCALL_INPUT`.
pub fn input_span(r: &CallRegs, n: u64, Ghost(regs): Ghost<Regs>) -> (s: Result<
    Option<(u64, u64)>,
    u16,
>)
    requires
        agrees(*r, regs),
        n < 0x1_0000_0000,
    ensures
        s matches Err(st) ==> {
            &&& child::input_failure(regs, n as nat, None) == Some(st as nat)
            &&& forall|p: Seq<u8>| #[trigger]
                child::input_failure(regs, n as nat, Some(p)) == Some(st as nat)
        },
        s matches Ok(None) ==> fast(child::control(regs)) && n <= child::fast_words(regs) && (
        forall|input: Option<Seq<u8>>| #[trigger]
            child::input_failure(regs, n as nat, input) is None),
        s matches Ok(Some((gpa, len))) ==> {
            &&& !fast(child::control(regs))
            &&& gpa as nat == child::input_gpa(regs)
            &&& len == 8 * n
            &&& gpa as nat % 4096 + len <= 4096
            &&& child::input_failure(regs, n as nat, None) == Some(
                status::INVALID_HYPERCALL_INPUT.0 as nat,
            )
            &&& forall|p: Seq<u8>| #[trigger] child::input_failure(regs, n as nat, Some(p)) is None
        },
{
    let gpa = input_gpa(r, Ghost(regs));
    proof {
        lemma_input(gpa);
    }
    if is_fast(r, Ghost(regs)) {
        if n > fast_words(r, Ghost(regs)) {
            Err(status::INVALID_HYPERCALL_INPUT.0)
        } else {
            Ok(None)
        }
    } else if 8 * n > 4096 - (gpa & 0xfff) {
        Err(status::INVALID_HYPERCALL_INPUT.0)
    } else if gpa & 7 != 0 {
        Err(status::INVALID_ALIGNMENT.0)
    } else {
        Ok(Some((gpa, 8 * n)))
    }
}

/// The TLFS's result value of a call that completes with status `st` and `reps` reps completed:
/// the status in bits 15:0, and the reps in bits 43:32 (hv-abi's `call_result`).
pub fn result(st: u16, reps: u16) -> (v: u64)
    requires
        reps <= 0xfff,
    ensures
        v == result_value(st, reps),
        v as nat == st as nat + reps as nat * 0x1_0000_0000,
{
    proof {
        lemma_result(st, reps);
    }
    (st as u64) | ((reps as u64) << 32u64)
}

/// Returns from a child's call that completes with status `st` and `reps` reps completed, from its
/// VMCALL of `len` bytes, as hv-spec's `abi::child::returned` has it: the result value in RAX in
/// 64-bit mode, and in EDX:EAX otherwise, each half zero-extended, and the VMCALL completed as hv
/// completes the root's (`root::complete`): RIP past it, the blocking by STI or MOV SS over,
/// RFLAGS.RF clear, and the single-step trap that it raises pending.
pub fn returned<B: ControlBlock>(block: &mut B, st: u16, reps: u16, len: u8)
    requires
        reps <= 0xfff,
    ensures
        final(block).guest() == completed(
            with_result(old(block).guest(), result_value(st, reps)),
            len,
        ),
        exists|mid: B| super::spec::call_answered(*old(block), mid, *final(block), st, reps, len),
        final(block).placement() == old(block).placement(),
        forall|caps: Caps| ready(*old(block), caps) ==> #[trigger] ready(*final(block), caps),
{
    let ghost before = *block;
    let v = result(st, reps);
    let efer = block.reg(Reg::Efer);
    let cs = block.reg(Reg::Attributes(Segment::Cs));
    if efer & 0x400 != 0 && cs & 0x2000 != 0 {
        block.set_reg(Reg::Gpr(0), v);
    } else {
        block.set_reg(Reg::Gpr(0), v & 0xffff_ffff);
        block.set_reg(Reg::Gpr(2), v >> 32);
    }
    proof {
        assert(long_mode(before.guest()) == (efer & 0x400 != 0 && cs & 0x2000 != 0));
        assert(block.guest() == with_result(before.guest(), v));
    }
    let ghost mid = *block;
    complete(block, len);
    proof {
        assert(super::spec::call_answered(before, mid, *block, st, reps, len));
        assert forall|caps: Caps| ready(before, caps) implies #[trigger] ready(*block, caps) by {
            super::proofs::lemma_kept(before, *block, caps);
        }
    }
}

} // verus!
