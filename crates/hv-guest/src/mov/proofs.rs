// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The MOV decoder's proofs: its prefix scan counts the legacy prefixes as hv-hwspec does, and the
//! MOV that it finds after them (`spec::decoded`) is exactly what `insn::mov::encodes` relates the
//! bytes to: sound, since the bytes encode what it finds, and complete, since it finds whatever
//! they encode.

use vstd::prelude::*;

use super::spec::{decoded, legacy, size_of};
use hv_hwspec::insn::mov::{
    Mov, address_size, body_encodes, byte_at, encodes, imm_len, imm_value, le, mem_len,
};
use hv_hwspec::insn::{Mode, operand_size, prefix_count, prefix_group, prefix_len, prefixes_ok};

verus! {

/// One more byte of legacy prefixes: the prefixes stay one per group if the byte's group is none
/// of the earlier ones', and they contain what they did and the byte.
pub proof fn lemma_step(bytes: Seq<u8>, i: int)
    requires
        0 <= i < bytes.len(),
    ensures
        prefixes_ok(bytes.take(i + 1)) == (prefixes_ok(bytes.take(i)) && forall|k: int|
            0 <= k < i ==> prefix_group(#[trigger] bytes[k]) != prefix_group(bytes[i])),
        forall|x: u8| #[trigger]
            bytes.take(i + 1).contains(x) == (bytes.take(i).contains(x) || bytes[i] == x),
{
    let (a, b) = (bytes.take(i), bytes.take(i + 1));
    assert(b == a.push(bytes[i]));
    if prefixes_ok(b) {
        assert forall|k: int| 0 <= k < i implies prefix_group(#[trigger] bytes[k]) != prefix_group(
            bytes[i],
        ) by {
            assert(b[k] == bytes[k] && b[i] == bytes[i]);
        }
        assert forall|j: int, k: int| 0 <= j < k < a.len() implies #[trigger] prefix_group(a[j])
            != #[trigger] prefix_group(a[k]) by {
            assert(a[j] == b[j] && a[k] == b[k]);
        }
    }
    if prefixes_ok(a) && forall|k: int|
        0 <= k < i ==> prefix_group(#[trigger] bytes[k]) != prefix_group(bytes[i]) {
        assert forall|j: int, k: int| 0 <= j < k < b.len() implies #[trigger] prefix_group(b[j])
            != #[trigger] prefix_group(b[k]) by {
            if k < i {
                assert(a[j] == b[j] && a[k] == b[k]);
            } else {
                assert(b[j] == bytes[j] && b[k] == bytes[i]);
            }
        }
    }
    assert forall|x: u8| #[trigger] b.contains(x) == (a.contains(x) || bytes[i] == x) by {
        if b.contains(x) {
            let k = choose|k: int| 0 <= k < b.len() && b[k] == x;
            if k < i {
                assert(a[k] == x);
            }
        }
        if a.contains(x) {
            let k = choose|k: int| 0 <= k < a.len() && a[k] == x;
            assert(b[k] == x);
        }
        if bytes[i] == x {
            assert(b[i] == x);
        }
    }
}

/// `bytes` start with `i` legacy prefixes, if their first `i` bytes are prefixes and the next one,
/// if any, isn't.
pub proof fn lemma_count(bytes: Seq<u8>, i: int)
    requires
        0 <= i <= bytes.len(),
        forall|k: int| 0 <= k < i ==> prefix_group(#[trigger] bytes[k]) is Some,
        i == bytes.len() || prefix_group(bytes[i]) is None,
    ensures
        prefix_count(bytes) == i,
    decreases i,
{
    if i > 0 {
        let rest = bytes.drop_first();
        assert forall|k: int| 0 <= k < i - 1 implies prefix_group(#[trigger] rest[k]) is Some by {
            assert(rest[k] == bytes[k + 1]);
        }
        if i - 1 < rest.len() {
            assert(rest[i - 1] == bytes[i]);
        }
        lemma_count(rest, i - 1);
        assert(prefix_group(bytes[0]) is Some);
    }
}

/// The value of `k` bytes from index `i` is the same in two sequences that agree there.
pub proof fn lemma_le_agree(a: Seq<u8>, b: Seq<u8>, i: int, k: nat)
    requires
        0 <= i,
        i + k <= a.len(),
        i + k <= b.len(),
        forall|j: int| i <= j < i + k ==> a[j] == b[j],
    ensures
        le(a, i, k) == le(b, i, k),
    decreases k,
{
    if k > 0 {
        lemma_le_agree(a, b, i + 1, (k - 1) as nat);
    }
}

/// The value that a C6h or C7h store of `size` bytes writes, from the immediate at index `s + at`
/// of `bytes`, is the one from index `at` of the bytes from `s` on.
pub proof fn lemma_imm_tail(bytes: Seq<u8>, s: int, at: int, size: nat)
    requires
        0 <= s,
        0 <= at,
        s + at + imm_len(size) <= bytes.len(),
    ensures
        imm_value(bytes, s + at, size) == imm_value(
            bytes.subrange(s, bytes.len() as int),
            at,
            size,
        ),
{
    let tail = bytes.subrange(s, bytes.len() as int);
    lemma_le_shift(bytes, s, at, imm_len(size));
    assert(le(bytes, s + at, imm_len(size)) == le(tail, at, imm_len(size)));
}

/// The value of `k` bytes from index `i` of the bytes of `bytes` from `s` on is that of `k` bytes
/// from index `s + i` of `bytes`.
pub proof fn lemma_le_shift(bytes: Seq<u8>, s: int, i: int, k: nat)
    requires
        0 <= s,
        0 <= i,
        s + i + k <= bytes.len(),
    ensures
        le(bytes.subrange(s, bytes.len() as int), i, k) == le(bytes, s + i, k),
    decreases k,
{
    if k > 0 {
        lemma_le_shift(bytes, s, i + 1, (k - 1) as nat);
    }
}

/// What `decoded` reads of the bytes after the prefixes, the opcode, ModRM, and the SIB byte, as
/// `body` reads them from `bytes`.
pub proof fn lemma_tail(mode: Mode, bytes: Seq<u8>, osize: nat, asize: nat)
    requires
        prefix_len(mode, bytes) < bytes.len(),
        osize == operand_size(mode, bytes),
        asize == address_size(mode, bytes),
    ensures
        ({
            let s = prefix_len(mode, bytes) as int;
            let n = bytes.len() as int;
            let tail = bytes.subrange(s, n);
            &&& tail.len() == n - s
            &&& byte_at(tail, 0) == bytes[s]
            &&& byte_at(tail, 1) == if s + 1 < n {
                bytes[s + 1]
            } else {
                0
            }
            &&& byte_at(tail, 2) == if s + 2 < n {
                bytes[s + 2]
            } else {
                0
            }
        }),
{
}

/// The opcode bytes of an encoding, `op`, start the bytes after the prefixes, `tail`: where `op`
/// has bytes, the two agree, and the memory operand that ModRM gives has the same length in both.
proof fn lemma_window(op: Seq<u8>, tail: Seq<u8>, asize: nat)
    requires
        op.len() <= tail.len(),
        op =~= tail.take(op.len() as int),
        op.len() >= 2,
        asize == 16 || asize == 32 || asize == 64,
        op.len() >= 1 + mem_len(asize, byte_at(op, 1), byte_at(op, 2)) || op.len() >= 1 + mem_len(
            asize,
            byte_at(tail, 1),
            byte_at(tail, 2),
        ),
    ensures
        byte_at(op, 0) == byte_at(tail, 0),
        byte_at(op, 1) == byte_at(tail, 1),
        mem_len(asize, byte_at(op, 1), byte_at(op, 2)) == mem_len(
            asize,
            byte_at(tail, 1),
            byte_at(tail, 2),
        ),
{
    assert(op[0] == tail[0] && op[1] == tail[1]);
    let m = byte_at(tail, 1);
    if asize != 16 && m & 7 == 4 {
        assert(mem_len(asize, m, byte_at(op, 2)) >= 2);
        assert(mem_len(asize, m, byte_at(tail, 2)) >= 2);
        assert(op[2] == tail[2]);
    }
}

/// What the decoder finds after the prefixes, the bytes encode: a MOV that `decoded` gives, with
/// legacy prefixes one per group and none of LOCK, F2h, and F3h, is the one that the bytes encode,
/// with the prefixes and the bytes that it takes.
pub proof fn lemma_sound(mode: Mode, bytes: Seq<u8>, mov: Mov, k: nat)
    requires
        bytes.len() <= 15,
        prefixes_ok(legacy(bytes)),
        !legacy(bytes).contains(0xf0u8),
        !legacy(bytes).contains(0xf2u8),
        !legacy(bytes).contains(0xf3u8),
        decoded(mode, bytes) == Some((mov, k)),
    ensures
        encodes(mode, bytes, mov, prefix_len(mode, bytes) + k),
{
    let s = prefix_len(mode, bytes) as int;
    let n = bytes.len() as int;
    let len = s + k;
    let tail = bytes.subrange(s, n);
    let op = bytes.subrange(s, len);
    let asize = address_size(mode, bytes);
    let size = size_of(byte_at(tail, 0), operand_size(mode, bytes));
    assert(asize == 16 || asize == 32 || asize == 64);
    assert(k <= tail.len());
    assert(op =~= tail.take(k as int));
    let o = byte_at(tail, 0);
    if 0xa0 <= o <= 0xa3 {
        assert(op[0] == tail[0]);
    } else {
        lemma_window(op, tail, asize);
        if o == 0xc6 || o == 0xc7 {
            let at = 1 + mem_len(asize, byte_at(tail, 1), byte_at(tail, 2));
            assert forall|j: int| at <= j < at + imm_len(size) implies op[j] == tail[j] by {}
            lemma_le_agree(op, tail, at as int, imm_len(size));
        }
    }
    assert(body_encodes(
        op,
        hv_hwspec::insn::rex_of(mode, bytes),
        operand_size(mode, bytes),
        asize,
        mov,
    ));
}

/// Whatever the bytes encode, the decoder finds: an encoding's legacy prefixes are one per group,
/// with none of LOCK, F2h, and F3h, and `decoded` gives its MOV, with the bytes after the prefixes
/// that it takes.
pub proof fn lemma_complete(mode: Mode, bytes: Seq<u8>, mov: Mov, len: nat)
    requires
        encodes(mode, bytes, mov, len),
    ensures
        prefixes_ok(legacy(bytes)),
        !legacy(bytes).contains(0xf0u8),
        !legacy(bytes).contains(0xf2u8),
        !legacy(bytes).contains(0xf3u8),
        decoded(mode, bytes) == Some((mov, (len - prefix_len(mode, bytes)) as nat)),
{
    let s = prefix_len(mode, bytes) as int;
    let n = bytes.len() as int;
    let tail = bytes.subrange(s, n);
    let op = bytes.subrange(s, len as int);
    let asize = address_size(mode, bytes);
    assert(asize == 16 || asize == 32 || asize == 64);
    let size = size_of(byte_at(op, 0), operand_size(mode, bytes));
    assert(op.len() >= 2);
    assert(op =~= tail.take(op.len() as int));
    let o = byte_at(op, 0);
    if 0xa0 <= o <= 0xa3 {
        assert(op[0] == tail[0]);
    } else {
        lemma_window(op, tail, asize);
        if o == 0xc6 || o == 0xc7 {
            let at = 1 + mem_len(asize, byte_at(op, 1), byte_at(op, 2));
            assert forall|j: int| at <= j < at + imm_len(size) implies op[j] == tail[j] by {}
            lemma_le_agree(op, tail, at as int, imm_len(size));
        }
    }
}

} // verus!
