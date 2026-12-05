// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The decoder's lemmas: how the legacy prefixes grow byte by byte, and that `spec::decoded` gives
//! exactly the instruction and length that `insn::encodes` relates the bytes to.

use hv_hwspec::insn::proofs::lemma_len;
use hv_hwspec::insn::*;
use vstd::prelude::*;

use super::spec::{decoded, legacy};

verus! {

/// Taking one more byte, a legacy prefix, onto the first `i` bytes keeps the prefixes at most one
/// per group exactly when no earlier byte is in its group, and adds that byte to what they hold.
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
        let g = prefix_group(bytes[i]);
        assert forall|k: int| 0 <= k < i implies prefix_group(bytes[k]) != g by {
            assert(prefix_group(b[k]) != prefix_group(b[i]));
        }
        assert forall|j: int, k: int| 0 <= j < k < a.len() implies #[trigger] prefix_group(a[j])
            != #[trigger] prefix_group(a[k]) by {
            assert(prefix_group(b[j]) != prefix_group(b[k]));
        }
    }
    assert forall|x: u8| #[trigger] b.contains(x) implies a.contains(x) || bytes[i] == x by {
        let k = choose|k: int| 0 <= k < b.len() && b[k] == x;
        if k < i {
            assert(a[k] == x);
        }
    }
    assert forall|x: u8| a.contains(x) || bytes[i] == x implies #[trigger] b.contains(x) by {
        if a.contains(x) {
            let k = choose|k: int| 0 <= k < a.len() && a[k] == x;
            assert(b[k] == x);
        } else {
            assert(b[i] == x);
        }
    }
}

/// `bytes` start with `i` legacy prefixes when their first `i` bytes are legacy prefixes and the
/// next one, if any, isn't.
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
        if i < bytes.len() {
            assert(rest[i - 1] == bytes[i]);
        }
        lemma_count(rest, i - 1);
        assert(prefix_group(bytes[0]) is Some);
    }
}

/// The opcode bytes that `decoded` reads, after the prefixes, are `insn`'s encoding: with the
/// legacy prefixes at most one per group, the bytes encode it, with its length and its LOCK.
pub proof fn lemma_sound(mode: Mode, bytes: Seq<u8>, insn: Insn, body: nat)
    requires
        bytes.len() <= 15,
        prefixes_ok(legacy(bytes)),
        decoded(mode, bytes) == Some((insn, body)),
    ensures
        encodes(mode, bytes, insn, prefix_len(mode, bytes) + body, legacy(bytes).contains(0xf0u8)),
{
    let s = prefix_len(mode, bytes) as int;
    let op = bytes.subrange(s, s + body);
    if body == 1 {
        assert(op =~= seq![bytes[s]]);
    } else if body == 2 {
        assert(op =~= seq![bytes[s], bytes[s + 1]]);
    } else {
        assert(op =~= seq![bytes[s], bytes[s + 1], bytes[s + 2]]);
    }
}

/// Bytes that encode `insn` are ones in which `decoded` finds it, with its body's length: the
/// decoder refuses no encoding that the model gives. Table A-8's forms, which `decoded` looks for
/// after LMSW's and SMSW's register forms, take ModRM bytes that aren't those forms'.
pub proof fn lemma_complete(mode: Mode, bytes: Seq<u8>, insn: Insn, len: nat, lock: bool)
    requires
        encodes(mode, bytes, insn, len, lock),
    ensures
        decoded(mode, bytes) == Some((insn, (len - prefix_len(mode, bytes)) as nat)),
{
    lemma_len(mode, bytes, insn, len, lock);
    let s = prefix_len(mode, bytes) as int;
    let op = bytes.subrange(s, len as int);
    assert(op[0] == bytes[s]);
    if op.len() >= 2 {
        assert(op[1] == bytes[s + 1]);
    }
    if op.len() >= 3 {
        assert(op[2] == bytes[s + 2]);
    }
    assert(forall|m: u8|
        m == 0xd9 || m == 0xd1 || m == 0xc8 || m == 0xc9 || m == 0xfa || m == 0xfb ==> m >> 3u8
            != 0x1e && m >> 3u8 != 0x1c) by (bit_vector);
}

} // verus!
