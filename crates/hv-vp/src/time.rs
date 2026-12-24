// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Reference time's arithmetic, for the enlightenments' fast path 4 (docs/abi.md, "Enlightenment
//! fast paths"): the reference TSC page's scale for the TSC's frequency, and reference time at a
//! TSC, as hv-spec's `exit::time` defines them and OpenVMM's emulator computes them, in 128 bits
//! where a product needs them, so that the fast path and the forwarded one agree to the unit; the
//! page's sequence numbers; and for a timer that counts on a scaled clock, the way back, from the
//! clock's time to the TSC, and the clock's time rounded up.

use vstd::prelude::*;

use hv_abi_verus::tlfs::REFERENCE_TIME_HZ;
#[cfg(verus_only)]
use hv_spec::abi::U64_RANGE;
#[cfg(verus_only)]
use hv_spec::exit::time::{scale as spec_scale, scaled as spec_scaled};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(test)]
mod tests;

verus! {

/// 2^64, by which a 64.64 fixed-point product is shifted down.
const TWO_64: u128 = 0x1_0000_0000_0000_0000;

/// The reference TSC page's scale for a TSC of `hz` Hz (hv-spec's `exit::time::scale`): the
/// reference time's 100 ns units per TSC tick, `(10^7 << 64) / hz` rounded down, cut to 64 bits as
/// OpenVMM's emulator cuts it, and 0 for no frequency.
pub fn scale(hz: u64) -> (s: u64)
    ensures
        s as nat == spec_scale(hz as nat),
{
    if hz == 0 {
        return 0;
    }
    let units = REFERENCE_TIME_HZ as u128 * TWO_64;
    (units / hz as u128 % TWO_64) as u64
}

/// Reference time at TSC `tsc`, with scale `scale` (hv-spec's `exit::time::scaled`):
/// `(tsc * scale) >> 64`, which fits in 64 bits.
pub fn scaled(tsc: u64, scale: u64) -> (t: u64)
    ensures
        t as nat == spec_scaled(tsc as nat, scale as nat),
{
    proof {
        proofs::lemma_product(tsc, scale);
    }
    (tsc as u128 * scale as u128 / TWO_64) as u64
}

/// The time of the clock of scale `scale` at TSC `tsc`, rounded up: `scaled` rounds it down.
pub open spec fn spec_scaled_up(tsc: nat, scale: nat) -> nat {
    (tsc * scale + (U64_RANGE - 1) as nat) / U64_RANGE
}

/// The time of the clock of scale `scale` at TSC `tsc`, rounded up (`spec_scaled_up`), which fits
/// in 64 bits. The clock (`scaled`) reaches it at no TSC before `tsc`, and at the latest with its
/// next tick after `tsc`.
#[allow(clippy::manual_div_ceil, reason = "Verus has no specification for u128::div_ceil")]
pub fn scaled_up(tsc: u64, scale: u64) -> (t: u64)
    ensures
        t as nat == spec_scaled_up(tsc as nat, scale as nat),
        t <= spec_scaled(tsc as nat, scale as nat) + 1,
        forall|u: u64| u <= tsc ==> #[trigger] spec_scaled(u as nat, scale as nat) <= t,
        scale != 0 ==> forall|u: u64|
            t <= #[trigger] spec_scaled(u as nat, scale as nat) ==> tsc <= u,
{
    proof {
        proofs::lemma_scaled_up(tsc, scale);
    }
    ((tsc as u128 * scale as u128 + (TWO_64 - 1)) / TWO_64) as u64
}

/// The first TSC value at which the clock of scale `scale` (`scaled`) has reached `time`, or `None`
/// if it doesn't reach it at any 64-bit value.
#[allow(clippy::manual_div_ceil, reason = "Verus has no specification for u128::div_ceil")]
pub fn reached_at(time: u128, scale: u64) -> (r: Option<u64>)
    ensures
        r matches Some(first) ==> forall|tsc: u64|
            first <= tsc <==> time as nat <= #[trigger] spec_scaled(tsc as nat, scale as nat),
        r is None ==> forall|tsc: u64| #[trigger]
            spec_scaled(tsc as nat, scale as nat) < time as nat,
{
    if time == 0 {
        return Some(0);
    }
    if time >= scale as u128 {
        proof {
            proofs::lemma_never_reached(time, scale);
        }
        return None;
    }
    proof {
        proofs::lemma_reached_at(time, scale);
    }
    Some(((time * TWO_64 + (scale as u128 - 1)) / scale as u128) as u64)
}

/// The reference TSC page's sequence number after `sequence`: the next one, skipping the invalid
/// one, 0 (hv-abi's `tlfs::ReferenceTscPage::SEQUENCE_INVALID`), as OpenVMM's emulator does.
pub fn next_sequence(sequence: u32) -> (n: u32)
    ensures
        n != 0,
{
    if sequence == u32::MAX {
        1
    } else {
        sequence + 1
    }
}

} // verus!
