// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::vp::WakeSet;
use hv_spec::abi::apic::{bit, proofs::lemma_word, word};
use hv_spec::abi::encode::proofs::lemma_le_u32_bytes;
use hv_spec::abi::encode::{dwords, le_bytes, wake_set};
use hv_spec::hypercall::interrupt::proofs::flags;
use hv_spec::prim::VpIndex;
use vstd::prelude::*;

use crate::ports::interrupt::spec::bits;
use crate::ports::vps::MAX_VPS;

verus! {

proof fn lemma_byte_equal(a: u8, b: u8)
    requires
        forall|k: nat| k < 8 ==> #[trigger] bit(a as u32, k) == bit(b as u32, k),
    ensures
        a == b,
{
    assert(bit(a as u32, 0) == bit(b as u32, 0));
    assert(bit(a as u32, 1) == bit(b as u32, 1));
    assert(bit(a as u32, 2) == bit(b as u32, 2));
    assert(bit(a as u32, 3) == bit(b as u32, 3));
    assert(bit(a as u32, 4) == bit(b as u32, 4));
    assert(bit(a as u32, 5) == bit(b as u32, 5));
    assert(bit(a as u32, 6) == bit(b as u32, 6));
    assert(bit(a as u32, 7) == bit(b as u32, 7));
    assert(a == b) by (bit_vector)
        requires
            (a as u32 & (1u32 << 0u32) != 0) == (b as u32 & (1u32 << 0u32) != 0),
            (a as u32 & (1u32 << 1u32) != 0) == (b as u32 & (1u32 << 1u32) != 0),
            (a as u32 & (1u32 << 2u32) != 0) == (b as u32 & (1u32 << 2u32) != 0),
            (a as u32 & (1u32 << 3u32) != 0) == (b as u32 & (1u32 << 3u32) != 0),
            (a as u32 & (1u32 << 4u32) != 0) == (b as u32 & (1u32 << 4u32) != 0),
            (a as u32 & (1u32 << 5u32) != 0) == (b as u32 & (1u32 << 5u32) != 0),
            (a as u32 & (1u32 << 6u32) != 0) == (b as u32 & (1u32 << 6u32) != 0),
            (a as u32 & (1u32 << 7u32) != 0) == (b as u32 & (1u32 << 7u32) != 0),
    ;
}

/// Byte `j` of model dword `n` names the same eight VP indices as delivery byte `4*n + j`.
proof fn lemma_word_byte(w: WakeSet, n: nat, j: nat)
    requires
        n < 8,
        j < 4,
    ensures
        (word(bits(w), n, 32) >> ((8 * j) as u32)) as u8 == w.0@[(4 * n + j) as int],
{
    let d = word(bits(w), n, 32);
    let shift = (8 * j) as u32;
    let a = (d >> shift) as u8;
    let b = w.0@[(4 * n + j) as int];
    lemma_word(bits(w), n, 32);
    assert forall|k: nat| k < 8 implies #[trigger] bit(a as u32, k) == bit(b as u32, k) by {
        let i = 32 * n + 8 * j + k;
        let pos = (8 * j + k) as u32;
        let z = k as u32;
        assert(i / 8 == 4 * n + j && i % 8 == k);
        assert(bit(d, (8 * j + k) as nat) == bits(w)[i as int]);
        assert((a as u32 & (1u32 << z) != 0) == (d & (1u32 << pos) != 0)) by (bit_vector)
            requires
                a == (d >> shift) as u8,
                shift <= 24,
                z < 8,
                pos == shift + z,
        ;
        assert((b as u32 & (1u32 << z) != 0) == ((b >> (z as u64)) & 1 == 1)) by (bit_vector)
            requires
                z < 8,
        ;
    }
    lemma_byte_equal(a, b);
}

/// `dwords` appends four little-endian bytes per model word, in order.
proof fn lemma_prefix(w: WakeSet, n: nat)
    requires
        n <= 8,
    ensures
        dwords(Seq::new(8, |j: int| word(bits(w), j as nat, 32)).take(n as int)) == w.0@.take(
            (4 * n) as int,
        ),
    decreases n,
{
    let words = Seq::new(8, |j: int| word(bits(w), j as nat, 32));
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_prefix(w, k);
        lemma_word_byte(w, k, 0);
        lemma_word_byte(w, k, 1);
        lemma_word_byte(w, k, 2);
        lemma_word_byte(w, k, 3);
        let d = words[k as int];
        lemma_le_u32_bytes(d);
        assert(words.take(n as int).last() == d);
        assert(words.take(n as int).drop_last() =~= words.take(k as int));
        assert(dwords(words.take(n as int)) == dwords(words.take(k as int)) + le_bytes(
            d as nat,
            4,
        ));
        let off = (4 * k) as int;
        assert(d >> 0u32 == d) by (bit_vector);
        let last = seq![w.0@[off], w.0@[off + 1], w.0@[off + 2], w.0@[off + 3]];
        assert(last == le_bytes(d as nat, 4));
        assert(w.0@.take((4 * n) as int) =~= w.0@.take(off) + last);
    } else {
        assert(w.0@.take(0) =~= Seq::<u8>::empty());
    }
}

pub(super) proof fn lemma_written(w: WakeSet, before: Seq<u8>, after: Seq<u8>)
    requires
        before.len() == after.len(),
        32 <= after.len(),
        forall|j: int| 0 <= j < 32 ==> #[trigger] after[j] == w.0@[j],
        forall|j: int| 32 <= j < after.len() ==> #[trigger] after[j] == before[j],
    ensures
        after == w.0@ + before.skip(32),
        forall|vps: Set<VpIndex>|
            bits(w) == flags(vps, MAX_VPS as nat) ==> after.take(32) == #[trigger] wake_set(vps),
{
    let words = Seq::new(8, |j: int| word(bits(w), j as nat, 32));
    lemma_prefix(w, 8);
    assert(words.take(8) =~= words);
    assert(w.0@.take(32) =~= w.0@);
    assert(after =~= w.0@ + before.skip(32));
    assert(after.take(32) =~= w.0@);
}

} // verus!
