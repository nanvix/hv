// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::div_mod::{lemma_div_denominator, lemma_fundamental_div_mod_converse};
use vstd::arithmetic::power::{lemma_pow_adds, lemma_pow_positive, lemma_pow0, lemma_pow1, pow};
use vstd::prelude::*;

use hv_hypercall::page::proofs::{lemma_le_bytes, lemma_le_bytes_mod};
use hv_hypercall::page::spec::le_bytes as page_le_bytes;
use hv_partition::partition::vp::spec::regs_of;
use hv_spec::abi::decode::le_u64;
use hv_spec::abi::decode::vp::xmm;
use hv_spec::abi::encode::le_bytes;
use hv_spec::abi::xsave::{
    CHILD_XSTATE, LAST_COMPONENT, MAX_COMPONENT, XSAVE_REST, align64, area, area_end, area_size,
    features, has, layout, le_value, mxcsr_byte, mxcsr_init, rest, table_result, xcomp_bv,
    xcomp_byte, xmm_byte,
};
use hv_spec::abi::{cpu_support, reg_value, reset_value};
use hv_spec::prim::Regs;
use hv_spec::state::CpuidKey;

use super::RESET_FEATURES;
use super::spec::{mxcsr_loaded, reset_bytes};

verus! {

/// A VP's XSAVE components are among those that a child may enable.
pub proof fn lemma_features_within(cpuid: Map<CpuidKey, (nat, nat, nat, nat)>)
    ensures
        features(cpuid) & !0x2e7u64 == 0,
{
    let x = table_result(cpuid, 0xd, 0).0 as u64;
    assert(((3u64 | x) & 0x2e7u64) & !0x2e7u64 == 0) by (bit_vector);
}

/// Rounding `n` up with a mask, `m & !63` for `m` = `n + 63`, as `xsave::area_size` does, gives
/// `align64`.
pub proof fn lemma_align64(n: u64, m: u64)
    requires
        n < 0x1_0000_0000_0000,
        m == n + 63,
    ensures
        m & !63u64 == align64(n as nat),
        m & !63u64 <= m,
{
    assert(n % 64 == n & 63) by (bit_vector);
    assert(n & 63 == 0 ==> m & !63u64 == n) by (bit_vector)
        requires
            n < 0x1_0000_0000_0000,
            m == n + 63,
    ;
    assert(n & 63 != 0 ==> m & !63u64 == n + 64 - (n & 63)) by (bit_vector)
        requires
            n < 0x1_0000_0000_0000,
            m == n + 63,
    ;
    assert(m & !63u64 <= m) by (bit_vector);
}

/// A compacted area's end only grows as its components from `c` on are laid out.
pub proof fn lemma_area_end_grows(e: u64, c: nat, end: nat)
    ensures
        area_end(e, c, end) >= end,
    decreases MAX_COMPONENT + 1 - c,
{
    if c <= MAX_COMPONENT {
        let (size, _, flags, _) = layout(c);
        let start = if flags as u64 & 2 != 0 {
            align64(end)
        } else {
            end
        };
        if has(e, c) {
            lemma_area_end_grows(e, c + 1, start + size);
        } else {
            lemma_area_end_grows(e, c + 1, end);
        }
    }
}

/// A compacted area with components `e`, which a child may enable, ends where its components below
/// `c` end once `c` is past the last component that a child may enable.
pub proof fn lemma_area_end_past(e: u64, c: nat, end: nat)
    requires
        e & !CHILD_XSTATE == 0,
        LAST_COMPONENT < c,
    ensures
        area_end(e, c, end) == end,
    decreases MAX_COMPONENT + 1 - c,
{
    if c <= MAX_COMPONENT {
        let b = c as u64;
        assert(e & !0x2e7u64 == 0 && 10 <= b <= 62 ==> e & (1u64 << b) == 0) by (bit_vector);
        lemma_area_end_past(e, c + 1, end);
    }
}

/// What `cpu_support` reports for XSAVE component `c`, which a child may enable: the CPUs' layout
/// for it, `r` (`Blocks::cpuid`).
pub proof fn lemma_component(c: nat, r: [u32; 4])
    requires
        2 <= c <= LAST_COMPONENT,
        has(CHILD_XSTATE, c),
        layout(c) == (r[0] as nat, r[1] as nat, r[2] as nat, r[3] as nat),
    ensures
        cpu_support((0xd, c)) == (r[0] as nat, r[1] as nat, r[2] as nat, r[3] as nat),
{
    reveal(cpu_support);
}

/// The name of pair `k` of `pairs`, which no later pair has, gives the pair's value.
pub proof fn lemma_regs_of_last(pairs: Seq<(u32, u128)>, k: int)
    requires
        0 <= k < pairs.len(),
        forall|j: int| k < j < pairs.len() ==> #[trigger] pairs[j].0 != pairs[k].0,
    ensures
        regs_of(pairs).contains_key(pairs[k].0 as nat),
        regs_of(pairs)[pairs[k].0 as nat] == pairs[k].1 as int,
    decreases pairs.len(),
{
    let rest = pairs.drop_last();
    assert(pairs.last() == pairs[pairs.len() - 1]);
    if k < pairs.len() - 1 {
        assert(pairs[pairs.len() - 1].0 != pairs[k].0);
        assert(rest[k] == pairs[k]);
        assert forall|j: int| k < j < rest.len() implies #[trigger] rest[j].0 != rest[k].0 by {
            assert(rest[j] == pairs[j]);
        }
        lemma_regs_of_last(rest, k);
    }
}

/// A name that none of `pairs` has has no value.
pub proof fn lemma_regs_of_absent(pairs: Seq<(u32, u128)>, n: nat)
    requires
        forall|j: int| 0 <= j < pairs.len() ==> #[trigger] pairs[j].0 as nat != n,
    ensures
        !regs_of(pairs).contains_key(n),
    decreases pairs.len(),
{
    if pairs.len() > 0 {
        let rest = pairs.drop_last();
        assert(pairs.last() == pairs[pairs.len() - 1]);
        assert forall|j: int| 0 <= j < rest.len() implies #[trigger] rest[j].0 as nat != n by {
            assert(rest[j] == pairs[j]);
        }
        lemma_regs_of_absent(rest, n);
    }
}

/// The little-endian bytes of the little-endian value of bytes `q` are `q`.
pub proof fn lemma_le_bytes_value(q: Seq<u8>)
    ensures
        le_bytes(le_value(q), q.len()) == q,
    decreases q.len(),
{
    if q.len() == 0 {
        assert(le_bytes(le_value(q), 0) =~= q);
    } else {
        let t = q.skip(1);
        lemma_le_bytes_value(t);
        let v = le_value(q);
        lemma_fundamental_div_mod_converse(v as int, 256, le_value(t) as int, q[0] as int);
        assert(le_bytes(v, q.len()) == seq![(v % 256) as u8] + le_bytes(
            v / 256,
            (q.len() - 1) as nat,
        ));
        assert(seq![q[0]] + t =~= q);
    }
}

/// The little-endian bytes of `x`: its first `a` bytes, then those of `x / 256^a`.
pub proof fn lemma_le_bytes_append(x: nat, a: nat, b: nat)
    ensures
        pow(256, a) > 0,
        le_bytes(x, a + b) == le_bytes(x, a) + le_bytes((x as int / pow(256, a)) as nat, b),
    decreases a,
{
    lemma_pow_positive(256, a);
    if a == 0 {
        lemma_pow0(256);
        assert(le_bytes(x, 0) + le_bytes(x, b) =~= le_bytes(x, b));
    } else {
        let m = (a - 1) as nat;
        lemma_le_bytes_append(x / 256, m, b);
        lemma_pow_positive(256, m);
        lemma_pow_adds(256, 1, m);
        lemma_pow1(256);
        lemma_div_denominator(x as int, 256, pow(256, m));
        assert(le_bytes(x, a + b) == seq![(x % 256) as u8] + le_bytes(x / 256, m + b));
        assert(le_bytes(x, a) == seq![(x % 256) as u8] + le_bytes(x / 256, m));
        assert(le_bytes(x, a + b) =~= le_bytes(x, a) + le_bytes(
            (x as int / pow(256, a)) as nat,
            b,
        ));
    }
}

/// A `u128`'s 16 little-endian bytes are its low half's 8, then its high half's.
pub proof fn lemma_le_bytes_u128(v: u128)
    ensures
        le_bytes(v as nat, 16) == page_le_bytes(v as u64) + page_le_bytes((v >> 64u128) as u64),
{
    let (lo, hi) = (v as u64, (v >> 64u128) as u64);
    lemma_le_bytes_append(v as nat, 8, 8);
    assert(pow(256, 8) == 0x1_0000_0000_0000_0000) by {
        reveal_with_fuel(pow, 9);
    }
    assert((v as u64) as u128 == v % 0x1_0000_0000_0000_0000u128 && ((v >> 64u128) as u64) as u128
        == v / 0x1_0000_0000_0000_0000u128) by (bit_vector);
    lemma_le_bytes_mod(v as nat, 8);
    lemma_le_bytes(lo);
    lemma_le_bytes(hi);
}

/// Writing a `u128` `value`'s halves, as `xsave::write` does for XMM register `x`, into area
/// `before`, which gives `mid` and then `after`, sets the register's 16 bytes to the value's
/// little-endian bytes, at the place that hv-spec's `xsave::area` gives them, and leaves the
/// others.
pub proof fn lemma_xmm_bytes(before: Seq<u8>, mid: Seq<u8>, after: Seq<u8>, x: int, value: u128)
    requires
        0 <= x < 16,
        before.len() == 4096,
        mid == before.take(160 + 16 * x) + page_le_bytes(value as u64) + before.skip(
            160 + 16 * x + 8,
        ),
        after == mid.take(160 + 16 * x + 8) + page_le_bytes((value >> 64u128) as u64) + mid.skip(
            160 + 16 * x + 16,
        ),
    ensures
        after.len() == 4096,
        forall|i: int|
            0 <= i < 4096 && !(160 + 16 * x <= i < 160 + 16 * x + 16) ==> #[trigger] after[i]
                == before[i],
        forall|i: int|
            160 + 16 * x <= i < 160 + 16 * x + 16 ==> {
                &&& (i - 160) / 16 == x
                &&& #[trigger] after[i] == le_bytes(value as nat, 16)[(i - 160) % 16]
            },
{
    let off = 160 + 16 * x;
    lemma_le_bytes_u128(value);
    assert(mid.len() == 4096);
    assert forall|i: int| 0 <= i < 4096 && !(off <= i < off + 16) implies #[trigger] after[i]
        == before[i] by {
        assert(after[i] == mid[i]);
    }
    assert forall|i: int| off <= i < off + 16 implies (i - 160) / 16 == x && #[trigger] after[i]
        == le_bytes(value as nat, 16)[(i - 160) % 16] by {
        assert((i - 160) / 16 == x && (i - 160) % 16 == i - off);
        if i < off + 8 {
            assert(after[i] == mid[i]);
        }
    }
}

/// The bytes that `xsave::write` writes from XSAVE area `src` are hv-spec's area of components `e`
/// that registers `regs` hold (`xsave::area`): their XMM registers' bytes, SSE's state in
/// XSTATE_BV, XCOMP_BV for `e`, MXCSR as XRSTORS loads it from `src`, and the area's other bytes,
/// which give the rest of the state.
pub proof fn lemma_area_written(e: u64, regs: Regs, src: Seq<u8>, out: Seq<u8>)
    requires
        src.len() == 4096,
        out.len() == 4096,
        576 <= area_size(e) <= 4096,
        reg_value(regs, XSAVE_REST) == rest(e, src),
        forall|i: int|
            160 <= i < 416 ==> #[trigger] out[i] == le_bytes(
                reg_value(regs, xmm(((i - 160) / 16) as nat)) as nat,
                16,
            )[(i - 160) % 16],
        forall|i: int| 520 <= i < 528 ==> #[trigger] out[i] == page_le_bytes(xcomp_bv(e))[i - 520],
        out[512] == src[512] | 2,
        forall|i: int| 24 <= i < 28 ==> #[trigger] out[i] == mxcsr_loaded(src, i),
        forall|i: int|
            0 <= i < 4096 && !(24 <= i < 28) && !(160 <= i < 416) && i != 512 && !(520 <= i < 528)
                ==> #[trigger] out[i] == src[i],
    ensures
        out.subrange(0, area_size(e) as int) == area(e, regs),
{
    let sse = le_u64(src, 512) & 2 != 0;
    let q = Seq::new(
        area_size(e),
        |k: int|
            if xmm_byte(k) || xcomp_byte(k) {
                0
            } else if k == 512 {
                src[k] & 0xfd
            } else if mxcsr_byte(k) && !sse {
                mxcsr_init(k)
            } else {
                src[k]
            },
    );
    assert(rest(e, src) == le_value(q));
    lemma_le_bytes_value(q);
    lemma_le_bytes(xcomp_bv(e));
    let b = src[512];
    assert(b & 0xfd | 2 == b | 2) by (bit_vector);
    let target = area(e, regs);
    assert forall|k: int| 0 <= k < area_size(e) implies #[trigger] out[k] == target[k] by {
        if 24 <= k < 28 {
            assert(out[k] == mxcsr_loaded(src, k));
        }
    }
    assert(out.subrange(0, area_size(e) as int) =~= target);
}

/// The rest of an XSAVE area's state (`xsave::XSAVE_REST`) depends on none of its XMM registers'
/// bytes, nor on SSE's bit of XSTATE_BV, and on MXCSR's bytes only as XRSTORS loads them.
pub proof fn lemma_rest_kept(e: u64, s1: Seq<u8>, s2: Seq<u8>)
    requires
        area_size(e) <= s1.len(),
        area_size(e) <= s2.len(),
        forall|k: int|
            0 <= k < area_size(e) && !(24 <= k < 28) && !(160 <= k < 416) && k != 512
                ==> #[trigger] s1[k] == s2[k],
        s1[512] & 0xfd == s2[512] & 0xfd,
        forall|k: int| 24 <= k < 28 ==> #[trigger] mxcsr_loaded(s1, k) == mxcsr_loaded(s2, k),
    ensures
        rest(e, s1) == rest(e, s2),
{
    let sse1 = le_u64(s1, 512) & 2 != 0;
    let sse2 = le_u64(s2, 512) & 2 != 0;
    let q1 = Seq::new(
        area_size(e),
        |k: int|
            if xmm_byte(k) || xcomp_byte(k) {
                0
            } else if k == 512 {
                s1[k] & 0xfd
            } else if mxcsr_byte(k) && !sse1 {
                mxcsr_init(k)
            } else {
                s1[k]
            },
    );
    let q2 = Seq::new(
        area_size(e),
        |k: int|
            if xmm_byte(k) || xcomp_byte(k) {
                0
            } else if k == 512 {
                s2[k] & 0xfd
            } else if mxcsr_byte(k) && !sse2 {
                mxcsr_init(k)
            } else {
                s2[k]
            },
    );
    assert forall|k: int| 0 <= k < area_size(e) implies #[trigger] q1[k] == q2[k] by {
        if 24 <= k < 28 {
            assert(mxcsr_loaded(s1, k) == mxcsr_loaded(s2, k));
        }
    }
    assert(q1 =~= q2);
}

/// Zero bytes have the little-endian value 0.
proof fn lemma_le_value_zeros(s: Seq<u8>)
    requires
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] == 0,
    ensures
        le_value(s) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_le_value_zeros(s.skip(1));
    }
}

/// Bytes whose first `j` are zero have the little-endian value of the rest, `j` bytes up.
proof fn lemma_le_value_low_zeros(s: Seq<u8>, j: nat)
    requires
        j <= s.len(),
        forall|k: int| 0 <= k < j ==> #[trigger] s[k] == 0,
    ensures
        le_value(s) == pow(256, j) * le_value(s.skip(j as int)),
    decreases j,
{
    if j == 0 {
        assert(s.skip(0) =~= s);
        vstd::arithmetic::power::lemma_pow0(256);
    } else {
        let t = s.skip(1);
        lemma_le_value_low_zeros(t, (j - 1) as nat);
        assert(t.skip(j - 1) =~= s.skip(j as int));
        assert(pow(256, j) == 256 * pow(256, (j - 1) as nat)) by {
            vstd::arithmetic::power::lemma_pow_adds(256, 1, (j - 1) as nat);
            vstd::arithmetic::power::lemma_pow1(256);
        }
        vstd::arithmetic::mul::lemma_mul_is_associative(
            256,
            pow(256, (j - 1) as nat),
            le_value(s.skip(j as int)) as int,
        );
    }
}

/// The rest of the XSAVE state of a new VP, whose area `regs::build` resets, is its reset value:
/// MXCSR's power-up value, and zeros.
pub proof fn lemma_reset_rest(s: Seq<u8>)
    requires
        reset_bytes(RESET_FEATURES, s),
    ensures
        rest(RESET_FEATURES, s) == reset_value(XSAVE_REST),
{
    assert(area_size(RESET_FEATURES) == 576) by (compute_only);
    lemma_reset_rest_any(RESET_FEATURES, s);
}

/// The rest of the XSAVE state of an area of components `e` in its reset state is its reset value,
/// as for a new VP's (`lemma_reset_rest`): a SetVpCpuid that changes the components resets it so.
pub proof fn lemma_reset_rest_any(e: u64, s: Seq<u8>)
    requires
        reset_bytes(e, s),
        26 <= area_size(e) <= 4096,
    ensures
        rest(e, s) == reset_value(XSAVE_REST),
{
    let sse = le_u64(s, 512) & 2 != 0;
    let q = Seq::new(
        area_size(e),
        |k: int|
            if xmm_byte(k) || xcomp_byte(k) {
                0
            } else if k == 512 {
                s[k] & 0xfd
            } else if mxcsr_byte(k) && !sse {
                mxcsr_init(k)
            } else {
                s[k]
            },
    );
    assert(rest(e, s) == le_value(q));
    assert(2u8 & 0xfd == 0) by (bit_vector);
    assert forall|k: int| 0 <= k < q.len() && k != 24 && k != 25 implies #[trigger] q[k] == 0 by {}
    lemma_le_value_low_zeros(q, 24);
    let t = q.skip(24);
    assert(t[0] == 0x80 && t[1] == 0x1f);
    lemma_le_value_zeros(t.skip(1).skip(1));
    assert(le_value(t.skip(1)) == 0x1f) by {
        reveal_with_fuel(le_value, 2);
    }
    assert(le_value(t) == 0x1f80) by {
        reveal_with_fuel(le_value, 2);
    }
    assert(pow(256, 24) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000) by {
        reveal_with_fuel(pow, 25);
    }
}

} // verus!
