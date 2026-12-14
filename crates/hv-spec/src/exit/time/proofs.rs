// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::div_mod::{
    lemma_div_is_ordered, lemma_div_is_ordered_by_denominator, lemma_small_mod,
};
use vstd::arithmetic::mul::{lemma_mul_inequality, lemma_mul_strict_inequality};
use vstd::prelude::*;

use super::*;
use crate::exit::proofs::lemma_part_update;
use crate::invariant::{inv, inv_platform};
use crate::state::proofs::lemma_vp_update;

verus! {

/// Reference time agrees with the reference TSC page: at every guest TSC, what a guest computes
/// from the page that hv writes, with the platform's scale and an offset of 0, is what the counter
/// reads.
pub proof fn lemma_page_agrees(part: Partition, tsc: nat, hz: nat)
    ensures
        page_time(guest_tsc(part, tsc), scale(hz), 0) == reference_time(part, tsc, hz) as int,
{
}

/// The counter is monotone in the guest's TSC: it never goes backward while the offset stays the
/// same, except when the guest's TSC wraps at 2^64, and only as far as the guest's TSC itself
/// doesn't go backward. In a partition, a read at a guest TSC no earlier than another's reads no
/// less, whatever the TSC's frequency.
pub proof fn lemma_monotonic(part: Partition, tsc1: nat, tsc2: nat, hz: nat)
    requires
        guest_tsc(part, tsc1) <= guest_tsc(part, tsc2),
    ensures
        reference_time(part, tsc1, hz) <= reference_time(part, tsc2, hz),
{
    let (t1, t2, s) = (guest_tsc(part, tsc1), guest_tsc(part, tsc2), scale(hz));
    lemma_mul_inequality(t1 as int, t2 as int, s as int);
    lemma_div_is_ordered((t1 * s) as int, (t2 * s) as int, U64_RANGE as int);
}

/// Where the TSC runs faster than 10 MHz, as hv needs for fast path 4 (`invariant::inv_platform`),
/// and its frequency fits in 64 bits, the scale needs no cut: it's `(10^7 << 64) / hz`, above 0 and
/// below 2^64. And reference time at a 64-bit TSC fits in the counter's 64 bits.
pub proof fn lemma_scale_fits(hz: nat, tsc: nat)
    requires
        (REFERENCE_TIME_HZ as nat) < hz,
        hz < U64_RANGE,
        tsc < U64_RANGE,
    ensures
        scale(hz) == REFERENCE_TIME_HZ as nat * U64_RANGE / hz,
        0 < scale(hz) < U64_RANGE,
        scaled(tsc, scale(hz)) < U64_RANGE,
{
    let n = REFERENCE_TIME_HZ as nat * U64_RANGE;
    // The scale is below 2^64, since 10^7 * 2^64 is below hz * 2^64.
    lemma_mul_strict_inequality(REFERENCE_TIME_HZ as int, hz as int, U64_RANGE as int);
    assert(n / hz < U64_RANGE) by (nonlinear_arith)
        requires
            n < hz * U64_RANGE,
            hz > 0,
    ;
    // It's at least 10^7 * 2^64 / 2^64, which is 10^7.
    lemma_div_is_ordered_by_denominator(n as int, hz as int, U64_RANGE as int);
    assert(n / U64_RANGE == REFERENCE_TIME_HZ as nat) by (nonlinear_arith)
        requires
            n == REFERENCE_TIME_HZ as nat * U64_RANGE,
    ;
    let s = n / hz;
    lemma_small_mod(s, U64_RANGE);
    assert(scaled(tsc, s) < U64_RANGE) by (nonlinear_arith)
        requires
            tsc < U64_RANGE,
            s < U64_RANGE,
    ;
}

/// Wherever hv has reference time, fast path 4, the scale for the platform's TSC needs no cut, and
/// fits in 64 bits, as reference time at a 64-bit TSC does (`lemma_scale_fits`): the platform's
/// TSC runs faster than 10 MHz there (`invariant::inv_platform`).
pub proof fn lemma_offered_scale_fits(s: State, tsc: nat)
    requires
        inv_platform(s),
        crate::hypercall::fast_path::has(s.platform, 4),
        tsc < U64_RANGE,
    ensures
        scale(s.platform.tsc_frequency) == REFERENCE_TIME_HZ as nat * U64_RANGE
            / s.platform.tsc_frequency,
        0 < scale(s.platform.tsc_frequency) < U64_RANGE,
        scaled(tsc, scale(s.platform.tsc_frequency)) < U64_RANGE,
{
    lemma_scale_fits(s.platform.tsc_frequency, tsc);
}

/// A child VP's access to the VP index's or reference time's MSRs preserves the invariant: it
/// changes only the VP's registers, and the partition's reference TSC MSR.
pub proof fn lemma_time_access(s: State, v: VpRef, msr: nat, write: bool, tsc: nat, info: ExitInfo)
    requires
        inv(s),
        s.has_vp(v),
    ensures
        inv(time_access(s, v, msr, write, tsc, info)),
{
    let part = s.partitions[v.partition];
    let regs = s.vp(v).regs;
    let value = wrmsr_value(regs);
    if !write {
        let read = time_value(s, v, msr, tsc);
        lemma_vp_update(s, v, Vp { regs: msr_read(regs, read, info), ..s.vp(v) });
    } else if msr != MSR_REFERENCE_TSC as nat || !tsc_page_write_valid(part, value) {
        lemma_vp_update(s, v, Vp { regs: msr_refused(regs, info), ..s.vp(v) });
    } else {
        let page = HypercallPage { reference_tsc: value, ..part.hypercall_page };
        let t = s.with_partition(v.partition, Partition { hypercall_page: page, ..part });
        lemma_part_update(s, v.partition, Partition { hypercall_page: page, ..part });
        assert(t.vp(v) == s.vp(v));
        lemma_vp_update(t, v, Vp { regs: msr_written(regs, info), ..s.vp(v) });
    }
}

} // verus!
