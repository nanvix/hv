// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::power::pow;
use vstd::prelude::*;

use hv_spec::abi::decode::le_u64;
use hv_spec::abi::xsave::{
    CHILD_XSTATE, LAST_COMPONENT, XSAVE_REST, align64, area_end, area_size, features, has,
    le_value, rest, table_result, xcomp_byte, xmm_byte,
};
use hv_spec::abi::{cpu_support, host_cpuid, reset_value};
use hv_spec::state::CpuidKey;

use super::RESET_FEATURES;
use super::spec::reset_bytes;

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
    decreases LAST_COMPONENT + 1 - c,
{
    if c <= LAST_COMPONENT {
        let (size, _, flags, _) = cpu_support((0xd, c));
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

/// What `cpu_support` reports for XSAVE component `c`, which a child may enable: the CPU's
/// results `r` (`Blocks::cpuid`).
pub proof fn lemma_component(c: nat, r: [u32; 4])
    requires
        2 <= c <= LAST_COMPONENT,
        has(CHILD_XSTATE, c),
        host_cpuid((0xd, c)) == (r[0] as nat, r[1] as nat, r[2] as nat, r[3] as nat),
    ensures
        cpu_support((0xd, c)) == (r[0] as nat, r[1] as nat, r[2] as nat, r[3] as nat),
{
    reveal(cpu_support);
}

/// The rest of an XSAVE area's state (`xsave::XSAVE_REST`) depends on none of its XMM registers'
/// bytes, nor on SSE's bit of XSTATE_BV.
pub proof fn lemma_rest_kept(e: u64, s1: Seq<u8>, s2: Seq<u8>)
    requires
        area_size(e) <= s1.len(),
        s1.len() == s2.len(),
        forall|k: int|
            0 <= k < s1.len() && !(160 <= k < 416) && k != 512 ==> #[trigger] s1[k] == s2[k],
        s1[512] & 0xfd == s2[512] & 0xfd,
    ensures
        rest(e, s1) == rest(e, s2),
{
    assert(Seq::new(
        area_size(e),
        |k: int|
            if xmm_byte(k) || xcomp_byte(k) {
                0
            } else if k == 512 {
                s1[k] & 0xfd
            } else {
                s1[k]
            },
    ) =~= Seq::new(
        area_size(e),
        |k: int|
            if xmm_byte(k) || xcomp_byte(k) {
                0
            } else if k == 512 {
                s2[k] & 0xfd
            } else {
                s2[k]
            },
    ));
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
    let q = Seq::new(
        area_size(RESET_FEATURES),
        |k: int|
            if xmm_byte(k) || xcomp_byte(k) {
                0
            } else if k == 512 {
                s[k] & 0xfd
            } else {
                s[k]
            },
    );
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
