// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for a child's call: the registers' fields that the call path takes with masks and shifts
//! are hv-spec's.

use vstd::arithmetic::power2::{lemma_pow2_pos, lemma2_to64, lemma2_to64_rest, pow2};
use vstd::bits::lemma_u64_shr_is_div;
use vstd::prelude::*;

use hv_abi_verus::hypercall::control;
use hv_abi_verus::register::register_name;
use hv_abi_verus::tlfs;
use hv_spec::abi::decode::vp::xmm;
use hv_spec::abi::{self, U64_RANGE, child, field};
use hv_spec::prim::Regs;

use super::CallRegs;
use super::spec::{agrees, bank, model, names, result_value};
use crate::directory::{MAX_VPS, VP_WORDS};

verus! {

/// The 32-bit form's pair `high`:`low`, as the call path joins it, is the low halves' value.
pub proof fn lemma_pair(high: u64, low: u64)
    ensures
        (((high & 0xffff_ffff) << 32u64) | (low & 0xffff_ffff)) as nat == (high as nat
            % 0x1_0000_0000) * 0x1_0000_0000 + low as nat % 0x1_0000_0000,
{
    let (h, l) = (high & 0xffff_ffff, low & 0xffff_ffff);
    assert(h == high % 0x1_0000_0000 && l == low % 0x1_0000_0000) by (bit_vector)
        requires
            h == high & 0xffff_ffff,
            l == low & 0xffff_ffff,
    ;
    assert(h < 0x1_0000_0000 && l < 0x1_0000_0000 && ((high & 0xffff_ffff) << 32u64) | (low
        & 0xffff_ffff) == add(mul(h, 0x1_0000_0000), l)) by (bit_vector)
        requires
            h == high & 0xffff_ffff,
            l == low & 0xffff_ffff,
    ;
    assert(add(mul(h, 0x1_0000_0000), l) == h * 0x1_0000_0000 + l);
}

/// The control word and the input page's address that hv-spec gives a call from registers `regs`
/// are those that `r` passes.
pub proof fn lemma_control(r: CallRegs, regs: Regs)
    requires
        agrees(r, regs),
    ensures
        child::control(regs) == if r.long_mode {
            r.rcx as nat
        } else {
            (r.rdx as nat % 0x1_0000_0000) * 0x1_0000_0000 + r.rax as nat % 0x1_0000_0000
        },
        child::input_gpa(regs) == if r.long_mode {
            r.rdx as nat
        } else {
            (r.rbx as nat % 0x1_0000_0000) * 0x1_0000_0000 + r.rcx as nat % 0x1_0000_0000
        },
{
    lemma2_to64();
    assert(r.rcx as nat % U64_RANGE == r.rcx as nat);
    assert(r.rdx as nat % U64_RANGE == r.rdx as nat);
}

/// The call code and the fast flag that the call path takes from control word `w` with masks are
/// hv-spec's.
pub proof fn lemma_code(w: u64)
    ensures
        w & 0xffff <= 0xffff,
        (w & 0xffff) as nat == abi::code(w as nat),
        (w & 0x1_0000 != 0) == abi::fast(w as nat),
{
    lemma2_to64();
    assert(control::FAST == 0x1_0000 && control::CODE == 0xffff) by (compute_only);
    assert(w & 0xffff <= 0xffff && (w & 0xffff) == w % 0x1_0000) by (bit_vector);
    assert((w & 0x1_0000 != 0) == ((w / 0x1_0000) % 2 == 1)) by (bit_vector);
}

/// Word `k` of a fast call's input that hv-spec gives a call from registers `regs` is the one that
/// the call path takes from `r`: the 64-bit form has 14, the 32-bit form 2.
pub proof fn lemma_fast_word(r: CallRegs, regs: Regs, k: nat)
    requires
        agrees(r, regs),
    ensures
        child::fast_words(regs) == if r.long_mode {
            14nat
        } else {
            2nat
        },
        r.long_mode && 2 <= k < 14 ==> {
            let x = r.xmm[(k - 2) / 2];
            child::fast_word(regs, k) == if (k - 2) % 2 == 0 {
                (x as u64) as nat
            } else {
                ((x >> 64u128) as u64) as nat
            }
        },
        r.long_mode && k == 0 ==> child::fast_word(regs, k) == r.rdx as nat,
        r.long_mode && k == 1 ==> child::fast_word(regs, k) == r.r8 as nat,
        !r.long_mode && k == 0 ==> child::fast_word(regs, k) == (r.rbx as nat % 0x1_0000_0000)
            * 0x1_0000_0000 + r.rcx as nat % 0x1_0000_0000,
        !r.long_mode && k > 0 ==> child::fast_word(regs, k) == (r.rdi as nat % 0x1_0000_0000)
            * 0x1_0000_0000 + r.rsi as nat % 0x1_0000_0000,
{
    lemma2_to64();
    lemma2_to64_rest();
    assert(tlfs::FAST_PAIRS == 7 && tlfs::FAST_PAIRS_32 == 1) by (compute_only);
    assert(r.rdx as nat % U64_RANGE == r.rdx as nat);
    assert(r.r8 as nat % U64_RANGE == r.r8 as nat);
    if r.long_mode && 2 <= k < 14 {
        let j = ((k - 2) / 2) as nat;
        let x = r.xmm[j as int];
        assert(abi::reg_value(regs, xmm(j)) == x as int);
        let v = abi::reg_value(regs, xmm(j)) as nat;
        assert((x as u64) as u128 == x % 0x1_0000_0000_0000_0000) by (bit_vector);
        assert(((x >> 64u128) as u64) as u128 == x / 0x1_0000_0000_0000_0000) by (bit_vector);
        assert(x / 0x1_0000_0000_0000_0000 < 0x1_0000_0000_0000_0000) by (bit_vector);
        if (k - 2) % 2 == 0 {
            assert(child::fast_word(regs, k) == abi::field(v, 0, U64_RANGE));
            assert(abi::field(v, 0, U64_RANGE) == v % U64_RANGE);
        } else {
            assert(child::fast_word(regs, k) == abi::field(v, 64, U64_RANGE));
            assert(abi::field(v, 64, U64_RANGE) == (v / U64_RANGE) % U64_RANGE);
            assert((v / U64_RANGE) % U64_RANGE == v / U64_RANGE);
        }
    }
}

/// The input page's offset and alignment that the call path takes from address `gpa` with masks
/// are its remainders.
pub proof fn lemma_input(gpa: u64)
    ensures
        gpa & 0xfff <= 0xfff,
        (gpa & 0xfff) as nat == gpa as nat % 4096,
        (gpa & 7 == 0) == (gpa as nat % 8 == 0),
{
    assert(gpa & 0xfff <= 0xfff && (gpa & 0xfff) == gpa % 4096) by (bit_vector);
    assert((gpa & 7 == 0) == (gpa % 8 == 0)) by (bit_vector);
}

/// The fields of a flush's control word `w` that the call path takes with shifts and masks are
/// hv-spec's: the rep count, the rep start index, and the variable header's size.
pub proof fn lemma_flush_fields(w: u64)
    ensures
        ((w >> 32u64) & 0xfff) as nat == abi::rep_count(w as nat),
        ((w >> 48u64) & 0xfff) as nat == abi::rep_start(w as nat),
        ((w >> 17u64) & 0x3ff) as nat == child::variable_header(w as nat),
        (w >> 32u64) & 0xfff <= 0xfff,
        (w >> 48u64) & 0xfff <= 0xfff,
        (w >> 17u64) & 0x3ff <= 0x3ff,
{
    lemma2_to64();
    lemma2_to64_rest();
    assert(control::REP_COUNT_SHIFT == 32 && control::REP_START_SHIFT == 48 && control::MAX_REPS
        == 0xfff) by (compute_only);
    assert(tlfs::VARIABLE_HEADER_SHIFT == 17 && tlfs::MAX_VARIABLE_HEADER == 0x3ff)
        by (compute_only);
    assert(((w >> 32u64) & 0xfff) == (w / 0x1_0000_0000) % 0x1000 && (w >> 32u64) & 0xfff <= 0xfff)
        by (bit_vector);
    assert(((w >> 48u64) & 0xfff) == (w / 0x1_0000_0000_0000) % 0x1000 && (w >> 48u64) & 0xfff
        <= 0xfff) by (bit_vector);
    assert(((w >> 17u64) & 0x3ff) == (w / 0x2_0000) % 0x400 && (w >> 17u64) & 0x3ff <= 0x3ff)
        by (bit_vector);
}

/// VP set `targets`, which holds processor mask `mask` in its first word and nothing else, names
/// the mask's VPs (hv-spec's `mask_targets`), on every VP index that a partition can have.
pub proof fn lemma_mask(targets: [u64; VP_WORDS], mask: u64)
    requires
        targets[0] == mask,
        forall|k: int| 1 <= k < VP_WORDS ==> targets[k] == 0,
    ensures
        forall|i: nat|
            i < MAX_VPS ==> (#[trigger] names(targets, i) <==> child::mask_targets(
                mask as nat,
            ).contains(i)),
{
    assert forall|i: nat| i < MAX_VPS implies (#[trigger] names(targets, i)
        <==> child::mask_targets(mask as nat).contains(i)) by {
        lemma_pow2_pos(i % 64);
        if i < 64 {
            assert(Set::<nat>::range(0, 64).contains(i));
        } else {
            assert(targets[(i / 64) as int] == 0);
            assert(0nat / pow2(i % 64) == 0) by (nonlinear_arith)
                requires
                    pow2(i % 64) > 0,
            ;
        }
    }
}

/// Bit `k` of `x`, as the call path takes it with a shift and a mask, is hv-spec's `field`.
pub proof fn lemma_bit(x: u64, k: u64)
    requires
        k < 64,
    ensures
        ((x >> k) & 1) as nat == field(x as nat, k as nat, 2),
        (x >> k) & 1 <= 1,
{
    lemma_u64_shr_is_div(x, k);
    let y = x >> k;
    assert(y & 1 == y % 2 && y & 1 <= 1) by (bit_vector);
}

/// A mask's rank only grows with the bit below which it counts.
pub proof fn lemma_rank(mask: nat, j: nat, k: nat)
    requires
        j <= k,
    ensures
        child::rank(mask, j) <= child::rank(mask, k),
    decreases k,
{
    if j < k {
        lemma_rank(mask, j, (k - 1) as nat);
    }
}

/// VP set `targets`, which holds each bank of a sparse set whose valid-banks mask is `banks`
/// (`bank`), names the set's VPs (hv-spec's `set_targets`), on every VP index that a partition can
/// have.
pub proof fn lemma_sparse(targets: [u64; VP_WORDS], regs: Regs, p: Seq<u8>, banks: nat)
    requires
        forall|k: nat| k < VP_WORDS ==> targets[k as int] == #[trigger] bank(regs, p, banks, k),
    ensures
        forall|i: nat|
            i < MAX_VPS ==> (#[trigger] names(targets, i) <==> child::set_targets(
                regs,
                p,
                banks,
            ).contains(i)),
{
    assert forall|i: nat| i < MAX_VPS implies (#[trigger] names(targets, i) <==> child::set_targets(
        regs,
        p,
        banks,
    ).contains(i)) by {
        let k = i / 64;
        lemma_pow2_pos(i % 64);
        assert(targets[k as int] == bank(regs, p, banks, k));
        assert(Set::<nat>::range(0, 64 * 64).contains(i));
        if field(banks, k, 2) != 1 {
            assert(0nat / pow2(i % 64) == 0) by (nonlinear_arith)
                requires
                    pow2(i % 64) > 0,
            ;
        }
    }
}

/// The result value that the call path writes is the TLFS's: the status, plus the reps times
/// 2^32, as hv-spec's `abi::child::returned` computes it.
pub proof fn lemma_result(st: u16, reps: u16)
    requires
        reps <= 0xfff,
    ensures
        result_value(st, reps) as nat == st as nat + reps as nat * 0x1_0000_0000,
        result_value(st, reps) as nat == st as nat + reps as nat * vstd::arithmetic::power2::pow2(
            hv_abi_verus::hypercall::call_result::REPS_SHIFT as nat,
        ),
{
    lemma2_to64();
    assert(hv_abi_verus::hypercall::call_result::REPS_SHIFT == 32) by (compute_only);
    let (s, r) = (st as u64, reps as u64);
    assert(s <= 0xffff && r <= 0xfff ==> (s | (r << 32u64)) == add(s, mul(r, 0x1_0000_0000)))
        by (bit_vector);
    assert(add(s, mul(r, 0x1_0000_0000)) == s + r * 0x1_0000_0000);
}

/// What hv-spec's `abi::child::returned` puts in RAX and RDX is what `with_result` puts there: the
/// result value in RAX in 64-bit mode, and its halves, zero-extended, in EAX and EDX otherwise.
pub proof fn lemma_returned(regs: Regs, st: u16, reps: u16, len: nat)
    requires
        reps <= 0xfff,
    ensures
        ({
            let v = result_value(st, reps);
            let out = child::returned(regs, st as nat, reps as nat, len);
            &&& abi::long_mode(regs) ==> abi::reg_value(out, abi::reg(register_name::RAX))
                == v as int
            &&& !abi::long_mode(regs) ==> abi::reg_value(out, abi::reg(register_name::RAX)) == (v
                & 0xffff_ffff) as int && abi::reg_value(out, abi::reg(register_name::RDX)) == (v
                >> 32u64) as int
        }),
{
    lemma_result(st, reps);
    let v = result_value(st, reps);
    assert((v & 0xffff_ffff) == v % 0x1_0000_0000 && (v >> 32u64) == v / 0x1_0000_0000)
        by (bit_vector);
}

/// `model(r)` holds what `r` passes, in its form.
pub proof fn lemma_model(r: CallRegs)
    ensures
        agrees(r, model(r)),
{
    lemma2_to64();
    lemma_pow2_pos(125);
    let regs = model(r);
    assert(register_name::RAX.0 == 0x2_0000 && register_name::RBX.0 == 0x2_0003
        && register_name::RCX.0 == 0x2_0001 && register_name::RDX.0 == 0x2_0002
        && register_name::RSI.0 == 0x2_0006 && register_name::RDI.0 == 0x2_0007
        && register_name::R8.0 == 0x2_0008 && register_name::EFER.0 == 0x8_0001
        && register_name::CS.0 == 0x6_0001 && register_name::XMM0.0 == 0x3_0000) by (compute_only);
    let (efer, cs) = (
        abi::reg_value(regs, abi::reg(register_name::EFER)) as nat,
        abi::reg_value(regs, abi::reg(register_name::CS)) as nat,
    );
    if r.long_mode {
        assert(field(efer, 10, 2) == 1);
        assert(pow2(125) / pow2(125) == 1) by (nonlinear_arith)
            requires
                pow2(125) > 0,
        ;
        assert(field(cs, 125, 2) == 1);
    } else {
        assert(field(efer, 10, 2) == 0);
    }
    assert(abi::long_mode(regs) == r.long_mode);
    assert forall|k: nat| k < 6 implies #[trigger] abi::reg_value(regs, xmm(k))
        == r.xmm[k as int] as int by {
        if k == 0 {
        } else if k == 1 {
        } else if k == 2 {
        } else if k == 3 {
        } else if k == 4 {
        } else {
        }
    }
}

/// Word `k` of a call's input, with `p` from its input page, is the same from any two registers
/// that hold what `r` passes (`agrees`), where the call is fast in 64-bit mode only for the 14
/// words that its registers hold.
pub proof fn lemma_word_agrees(r: CallRegs, a: Regs, b: Regs, p: Seq<u8>, k: nat)
    requires
        agrees(r, a),
        agrees(r, b),
        abi::fast(child::control(a)) && r.long_mode ==> k < 14,
    ensures
        child::word(a, p, k) == child::word(b, p, k),
{
    lemma_control(r, a);
    lemma_control(r, b);
    lemma_fast_word(r, a, k);
    lemma_fast_word(r, b, k);
}

/// The VPs that a sparse VP set names, whose valid-banks mask is `banks`, are the same from any
/// two registers that hold what `r` passes, for a flush that fits its form's words
/// (`flush_failure`): each bank that `banks` has is below its variable header's end.
proof fn lemma_set_agrees(r: CallRegs, a: Regs, b: Regs, p: Seq<u8>, banks: nat)
    requires
        agrees(r, a),
        agrees(r, b),
        child::rank(banks, 64) == child::variable_header(child::control(a)),
        abi::fast(child::control(a)) && r.long_mode ==> 4 + child::variable_header(
            child::control(a),
        ) <= 14,
    ensures
        child::set_targets(a, p, banks) == child::set_targets(b, p, banks),
{
    assert forall|n: nat| #[trigger]
        child::set_targets(a, p, banks).contains(n) == child::set_targets(b, p, banks).contains(
            n,
        ) by {
        let k = (n / 64) as nat;
        if n < 64 * 64 && field(banks, k, 2) == 1 {
            assert(child::rank(banks, k + 1) == child::rank(banks, k) + 1);
            lemma_rank(banks, k + 1, 64);
            lemma_word_agrees(r, a, b, p, 4 + child::rank(banks, k));
        }
    }
    assert(child::set_targets(a, p, banks) =~= child::set_targets(b, p, banks));
}

/// hv-spec's call from registers `a` is the one from `b`, with any input, where both hold what
/// `r` passes (`agrees`): the call reads only those.
pub proof fn lemma_call_agrees(r: CallRegs, a: Regs, b: Regs, input: Option<Seq<u8>>)
    requires
        agrees(r, a),
        agrees(r, b),
    ensures
        child::call(a, input) == child::call(b, input),
{
    lemma_control(r, a);
    lemma_control(r, b);
    lemma_fast_word(r, a, 0);
    lemma_fast_word(r, b, 0);
    assert(child::flush_failure(a, input) == child::flush_failure(b, input));
    if child::flush_code(child::call_code(a)) && child::flush_failure(a, input) is None {
        let p = match input {
            Some(p) => p,
            None => Seq::empty(),
        };
        let w = child::control(a);
        assert(tlfs::FAST_PAIRS == 7 && tlfs::FAST_PAIRS_32 == 1) by (compute_only);
        assert(abi::fast(w) ==> child::flush_words(w) <= child::fast_words(a));
        lemma_word_agrees(r, a, b, p, 1);
        lemma_word_agrees(r, a, b, p, 2);
        if child::ex_form(abi::code(w)) {
            lemma_word_agrees(r, a, b, p, 3);
            let banks = child::word(a, p, 3) as nat;
            if child::rank(banks, 64) == child::variable_header(w) {
                lemma_set_agrees(r, a, b, p, banks);
            }
        }
        assert(child::flush(a, p) == child::flush(b, p));
    }
}

} // verus!
