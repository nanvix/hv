// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::div_mod::{lemma_div_denominator, lemma_fundamental_div_mod_converse};
use vstd::arithmetic::power::{lemma_pow_adds, lemma_pow_positive, lemma_pow0, lemma_pow1, pow};
use vstd::bits::lemma_u32_shr_is_div;
use vstd::prelude::*;

use hv_hwspec::bits::mask;
use hv_hypercall::page::proofs::{lemma_le_bytes, lemma_le_bytes_mod};
use hv_hypercall::page::spec::le_bytes as page_le_bytes;
use hv_partition::partition::vp::spec::regs_of;
use hv_partition::ports::spec::cpuid_of;
use hv_partition::ports::vps::CpuidEntry;
use hv_spec::abi::decode::vp::xmm;
use hv_spec::abi::decode::{le_u16, le_u32, le_u64};
use hv_spec::abi::encode::le_bytes;
use hv_spec::abi::xsave::{
    CHILD_XSTATE, LAST_COMPONENT, MAX_COMPONENT, XSAVE_REST, align64, area, area_end, area_size,
    area_valid, features, has, layout, le_value, mxcsr_byte, mxcsr_init, rest, table_result,
    xcomp_bv, xcomp_byte, xmm_byte,
};
use hv_spec::abi::{cpu_support, features_supported, field, host_cpuid, reg_value, reset_value};
use hv_spec::hypercall::vp::cpuid_allowed;
use hv_spec::prim::Regs;
use hv_spec::state::CpuidKey;

use super::super::regs::proofs::{lemma_le_u64_frame, lemma_zero_u128};
use super::RESET_FEATURES;
use super::spec::{keys_distinct, mxcsr_loaded, reset_bytes, xcr0_ok};

verus! {

/// A VP's XSAVE components are among those that a child may enable, and have x87 and SSE.
pub proof fn lemma_features_within(cpuid: Map<CpuidKey, (nat, nat, nat, nat)>)
    ensures
        features(cpuid) & !0x2e7u64 == 0,
        features(cpuid) & 3 == 3,
{
    let x = table_result(cpuid, 0xd, 0).0 as u64;
    assert(((3u64 | x) & 0x2e7u64) & !0x2e7u64 == 0) by (bit_vector);
    assert(((3u64 | x) & 0x2e7u64) & 3 == 3) by (bit_vector);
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

/// Bit `b` of `x` is set exactly where hv-spec's `field` reads 1 for it.
pub proof fn lemma_field_bit(x: u32, b: u32)
    requires
        b < 32,
    ensures
        (x & (1u32 << b) != 0) == (field(x as nat, b as nat, 2) == 1),
{
    lemma_u32_shr_is_div(x, b);
    let y = x >> b;
    assert((x & (1u32 << b) != 0) == (y % 2 == 1)) by (bit_vector)
        requires
            y == x >> b,
            b < 32,
    ;
}

/// The two low bytes of `x` are hv-spec's `field`s of 8 bits at bits 8 and 0.
pub proof fn lemma_field_bytes(x: u32)
    ensures
        field(x as nat, 8, 0x100) == ((x >> 8u32) as u8) as nat,
        field(x as nat, 0, 0x100) == (x as u8) as nat,
{
    lemma_u32_shr_is_div(x, 8);
    lemma_u32_shr_is_div(x, 0);
    assert(((x >> 8u32) as u8) as u32 == (x >> 8u32) % 256 && (x as u8) as u32 == x % 256 && x
        >> 0u32 == x) by (bit_vector);
}

/// Appending entry `e` to CPUID entries `s` gives `e`'s key `e`'s results.
pub proof fn lemma_cpuid_of_push(s: Seq<CpuidEntry>, e: CpuidEntry)
    ensures
        cpuid_of(s.push(e)) == cpuid_of(s).insert(e@.0, e@.1),
{
    assert(s.push(e).drop_last() =~= s);
    assert(s.push(e).last() == e);
}

/// Replacing entry `j` of CPUID entries `s`, whose keys are distinct, with entry `e` of the same
/// key gives the key `e`'s results, and keeps the keys distinct.
pub proof fn lemma_cpuid_of_update(s: Seq<CpuidEntry>, j: int, e: CpuidEntry)
    requires
        0 <= j < s.len(),
        s[j]@.0 == e@.0,
        keys_distinct(s),
    ensures
        cpuid_of(s.update(j, e)) == cpuid_of(s).insert(e@.0, e@.1),
        keys_distinct(s.update(j, e)),
    decreases s.len(),
{
    let t = s.update(j, e);
    let last = s.len() - 1;
    let r = s.drop_last();
    assert(s.last() == s[last] && t.last() == t[last]);
    if j == last {
        assert(t.drop_last() =~= r);
        assert(cpuid_of(t) =~= cpuid_of(s).insert(e@.0, e@.1));
    } else {
        assert(t.drop_last() =~= r.update(j, e));
        assert forall|a: int, b: int| #![trigger r[a], r[b]] 0 <= a < b < r.len() implies r[a]@.0
            != r[b]@.0 by {
            assert(r[a] == s[a] && r[b] == s[b]);
        }
        assert(r[j] == s[j]);
        lemma_cpuid_of_update(r, j, e);
        assert(t[last] == s[last]);
        assert(s[j]@.0 != s[last]@.0);
        assert(cpuid_of(t) =~= cpuid_of(s).insert(e@.0, e@.1));
    }
    assert forall|a: int, b: int| #![trigger t[a], t[b]] 0 <= a < b < t.len() implies t[a]@.0
        != t[b]@.0 by {
        if a == j {
            assert(t[b] == s[b] && s[j]@.0 != s[b]@.0);
        } else if b == j {
            assert(t[a] == s[a] && s[a]@.0 != s[j]@.0);
        } else {
            assert(t[a] == s[a] && t[b] == s[b]);
        }
    }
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

/// The key of entry `k` of CPUID entries `s`, which no later entry has, gives the entry's results.
pub proof fn lemma_cpuid_of_last(s: Seq<CpuidEntry>, k: int)
    requires
        0 <= k < s.len(),
        forall|j: int| k < j < s.len() ==> #[trigger] s[j]@.0 != s[k]@.0,
    ensures
        cpuid_of(s).contains_key(s[k]@.0),
        cpuid_of(s)[s[k]@.0] == s[k]@.1,
    decreases s.len(),
{
    let rest = s.drop_last();
    assert(s.last() == s[s.len() - 1]);
    if k < s.len() - 1 {
        assert(s[s.len() - 1]@.0 != s[k]@.0);
        assert(rest[k] == s[k]);
        assert forall|j: int| k < j < rest.len() implies #[trigger] rest[j]@.0 != rest[k]@.0 by {
            assert(rest[j] == s[j]);
        }
        lemma_cpuid_of_last(rest, k);
    }
}

/// A key that none of CPUID entries `s` has has no results.
pub proof fn lemma_cpuid_of_absent(s: Seq<CpuidEntry>, key: CpuidKey)
    requires
        forall|j: int| 0 <= j < s.len() ==> #[trigger] s[j]@.0 != key,
    ensures
        !cpuid_of(s).contains_key(key),
    decreases s.len(),
{
    if s.len() > 0 {
        let rest = s.drop_last();
        assert(s.last() == s[s.len() - 1]);
        assert forall|j: int| 0 <= j < rest.len() implies #[trigger] rest[j]@.0 != key by {
            assert(rest[j] == s[j]);
        }
        lemma_cpuid_of_absent(rest, key);
    }
}

/// CPUID entries `a` followed by `b` give `b`'s results, and `a`'s for the keys that `b` doesn't
/// give: `b` merged into `a`'s table.
pub proof fn lemma_cpuid_of_append(a: Seq<CpuidEntry>, b: Seq<CpuidEntry>)
    ensures
        cpuid_of(a + b) == cpuid_of(a).union_prefer_right(cpuid_of(b)),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(cpuid_of(a).union_prefer_right(cpuid_of(b)) =~= cpuid_of(a));
    } else {
        let rest = b.drop_last();
        lemma_cpuid_of_append(a, rest);
        assert((a + b).drop_last() =~= a + rest);
        assert((a + b).last() == b.last());
        assert(cpuid_of(a + b) =~= cpuid_of(a).union_prefer_right(cpuid_of(b)));
    }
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

/// XSETBV's AVX-512 condition, on bits 7:5 of XCR0.
#[verifier::bit_vector]
proof fn lemma_avx512(v: u64)
    ensures
        ((v & 0xe0) >> 5u64 == 0) == (v & 0xe0 == 0),
        ((v & 0xe0) >> 5u64 == 7) == (v & 0xe0 == 0xe0),
{
}

/// An XCR0 that enables x87 and only components of `e`, which a child may enable, with SSE under
/// AVX, and AVX-512's three components together and over AVX, as hv-spec's
/// `registers::xcr0_valid` takes it, is one that XSETBV loads for `e`: the pair rules of MPX's and
/// AMX's components don't arise, since `e` has none of them.
pub proof fn lemma_xcr0_ok(v: u64, e: u64)
    requires
        v & !e == 0,
        e & !0x2e7u64 == 0,
        v & 1 != 0,
        v & 4 == 0 || v & 2 != 0,
        v & 0xe0 == 0 || v & 0xe0 == 0xe0 && v & 4 != 0,
    ensures
        xcr0_ok(v, e),
{
    assert(1u64 << 0u64 == 1 && 1u64 << 1u64 == 2 && 1u64 << 2u64 == 4) by (bit_vector);
    assert(1u64 << 3u64 == 8 && 1u64 << 4u64 == 0x10) by (bit_vector);
    assert(1u64 << 17u64 == 0x2_0000 && 1u64 << 18u64 == 0x4_0000) by (bit_vector);
    assert(mask(7, 5) == 0xe0) by (compute);
    lemma_avx512(v);
    assert(v & 8 == 0 && v & 0x10 == 0 && v & 0x2_0000 == 0 && v & 0x4_0000 == 0) by (bit_vector)
        requires
            v & !e == 0,
            e & !0x2e7u64 == 0,
    ;
}

/// Bytes that agree but for bit 1 of the first give little-endian `u64`s that agree but for bit
/// 1: XSTATE_BV's SSE bit.
pub proof fn lemma_sse_only(s: Seq<u8>, t: Seq<u8>, off: int)
    requires
        s[off] & 0xfd == t[off] & 0xfd,
        forall|i: int| off < i < off + 8 ==> s[i] == t[i],
    ensures
        le_u64(s, off) & !2u64 == le_u64(t, off) & !2u64,
{
    let (a, b, c) = (s[off], t[off], s[off + 1]);
    assert(c == t[off + 1]);
    let (v, w) = (le_u16(s, off), le_u16(t, off));
    assert(((a as u16) | ((c as u16) << 8u16)) & !2u16 == ((b as u16) | ((c as u16) << 8u16))
        & !2u16) by (bit_vector)
        requires
            a & 0xfd == b & 0xfd,
    ;
    assert(s[off + 2] == t[off + 2] && s[off + 3] == t[off + 3]);
    let x = le_u16(s, off + 2);
    assert(((v as u32) | ((x as u32) << 16u32)) & !2u32 == ((w as u32) | ((x as u32) << 16u32))
        & !2u32) by (bit_vector)
        requires
            v & !2u16 == w & !2u16,
    ;
    assert(s[off + 4] == t[off + 4] && s[off + 5] == t[off + 5]);
    assert(s[off + 6] == t[off + 6] && s[off + 7] == t[off + 7]);
    let (y, z, h) = (le_u32(s, off), le_u32(t, off), le_u32(s, off + 4));
    assert(((y as u64) | ((h as u64) << 32u64)) & !2u64 == ((z as u64) | ((h as u64) << 32u64))
        & !2u64) by (bit_vector)
        requires
            y & !2u32 == z & !2u32,
    ;
}

/// MXCSR's bits 31:16 in XSAVE area `s` are clear exactly where its bytes 26 and 27 are zero.
pub proof fn lemma_mxcsr_high(s: Seq<u8>)
    ensures
        (le_u32(s, 24) & 0xffff_0000 == 0) == (s[26] == 0 && s[27] == 0),
{
    let (w0, w1, b0, b1) = (le_u16(s, 24), le_u16(s, 26), s[26], s[27]);
    assert((((w0 as u32) | ((w1 as u32) << 16u32)) & 0xffff_0000 == 0) == (w1 == 0))
        by (bit_vector);
    assert((((b0 as u16) | ((b1 as u16) << 8u16)) == 0) == (b0 == 0 && b1 == 0)) by (bit_vector);
}

/// An area `t` that keeps the XSAVE header of area `s`, valid for components `e`, which have x87
/// and SSE, but for XSTATE_BV's SSE bit, and whose MXCSR sets none of bits 31:16, is valid for `e`.
pub proof fn lemma_valid_kept(e: u64, s: Seq<u8>, t: Seq<u8>)
    requires
        area_valid(e, s),
        e & 3 == 3,
        t.len() == s.len(),
        forall|i: int| 512 < i < 576 ==> t[i] == s[i],
        t[512] & 0xfd == s[512] & 0xfd,
        t[26] == 0 && t[27] == 0,
    ensures
        area_valid(e, t),
{
    lemma_le_u64_frame(t, s, 520);
    lemma_sse_only(t, s, 512);
    let (x, y) = (le_u64(t, 512), le_u64(s, 512));
    assert(x & !e == 0) by (bit_vector)
        requires
            x & !2u64 == y & !2u64,
            y & !e == 0,
            e & 3 == 3,
    ;
    lemma_mxcsr_high(t);
}

/// An area of components `e` in its reset state (`spec::reset_bytes`), where `e` has x87 and SSE
/// and its compacted area fits the page, is valid for `e`.
pub proof fn lemma_reset_valid(e: u64, s: Seq<u8>)
    requires
        reset_bytes(e, s),
        e & 3 == 3,
        area_size(e) <= 4096,
    ensures
        area_valid(e, s),
{
    let z = Seq::new(4096, |i: int| 0u8);
    assert(2u8 & 0xfd == 0u8 & 0xfd) by (bit_vector);
    lemma_sse_only(s, z, 512);
    lemma_zero_u128(z, 512);
    let (p, q, x) = (le_u64(z, 512), le_u64(z, 520), le_u64(s, 512));
    assert(((p as u128) | ((q as u128) << 64u128)) == 0 ==> p == 0) by (bit_vector);
    assert(x & !e == 0) by (bit_vector)
        requires
            x & !2u64 == p & !2u64,
            p == 0,
            e & 3 == 3,
    ;
    lemma_mxcsr_high(s);
}

/// Merging CPUID entries that hv allows into table `t`, whose XSAVE components are x87, SSE, and
/// ones that a child may enable on hv's CPUs (`spec::features_hosted`), gives a table whose
/// components are too: an allowed entry for leaf 0Dh names its subleaf, and subleaf 0's enables
/// only components that a child may enable and the CPUs support (hv-spec's
/// `xsave::leaf_0d_supported`); without one, the merged table enables `t`'s components.
pub proof fn lemma_hosted_merged(
    t: Map<CpuidKey, (nat, nat, nat, nat)>,
    entries: Map<CpuidKey, (nat, nat, nat, nat)>,
)
    requires
        features(t) & !((host_cpuid((0xd, 0)).0 as u32 as u64 & CHILD_XSTATE) | 3) == 0,
        forall|k: CpuidKey| #[trigger] entries.contains_key(k) ==> cpuid_allowed(k, entries[k]),
    ensures
        features(t.union_prefer_right(entries)) & !((host_cpuid((0xd, 0)).0 as u32 as u64
            & CHILD_XSTATE) | 3) == 0,
{
    let m = t.union_prefer_right(entries);
    let exact = CpuidKey { leaf: 0xd, subleaf: Some(0) };
    let any = CpuidKey { leaf: 0xd, subleaf: None };
    let h = host_cpuid((0xd, 0)).0 as u32 as u64;
    reveal(cpuid_allowed);
    reveal(features_supported);
    if entries.contains_key(exact) {
        reveal(cpu_support);
        assert(cpuid_allowed(exact, entries[exact]));
        let x = entries[exact].0 as u64;
        assert(table_result(m, 0xd, 0) == entries[exact]);
        assert(((3u64 | x) & 0x2e7u64) & !((h & 0x2e7u64) | 3) == 0) by (bit_vector)
            requires
                x & !(0x2e7u64 & (h & 0x2e7u64)) == 0,
        ;
    } else {
        assert(!entries.contains_key(any)) by {
            if entries.contains_key(any) {
                assert(cpuid_allowed(any, entries[any]));
            }
        }
        assert(table_result(m, 0xd, 0) == table_result(t, 0xd, 0));
    }
}

} // verus!
