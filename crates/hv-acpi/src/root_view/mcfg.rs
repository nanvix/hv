// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's copy of the MCFG, which lists the firmware's allocations and one more, for hv-ctl's
//! segment (docs/architecture/hv-ctl.md, "Where it appears").
//!
//! hv-ctl's segment is FFFFh, or the highest number below it that the firmware's MCFG doesn't list.
//! Its allocation covers bus 0 to 0 at the ECAM range's base. The copy has revision 1 or later,
//! since Linux ignores an allocation above 4 GBytes in an MCFG of revision 0. A firmware without an
//! MCFG gets [`FRESH`]'s fixed part instead, which lists no allocations.
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use crate::Error;
use crate::bytes::read_u16;
#[cfg(verus_only)]
use crate::mcfg::McfgAllocation;
#[cfg(verus_only)]
use crate::mcfg::spec::allocations;
use crate::mcfg::{ALLOCATION_LEN, FIXED_LEN};
#[cfg(verus_only)]
use crate::write::spec::same_outside;
use crate::write::{copy, finish, write_u16, write_u64};
use vstd::prelude::*;

verus! {

/// The fixed part of an MCFG with no allocations, for a firmware that has none: revision 1, OEM ID
/// "NANVIX", OEM table ID "HV-CTL", OEM revision 1, creator ID "NNVX", creator revision 1, and the
/// reserved field.
pub const FRESH: [u8; FIXED_LEN] =
    *b"MCFG\x00\x00\x00\x00\x01\x00NANVIXHV-CTL\x00\x00\x01\x00\x00\x00NNVX\x01\x00\x00\x00\
    \x00\x00\x00\x00\x00\x00\x00\x00";

/// The number of whole allocations in the MCFG `t`.
fn count(t: &[u8]) -> (r: usize)
    requires
        t.len() >= FIXED_LEN,
    ensures
        r == spec::count(t@),
        FIXED_LEN + r * ALLOCATION_LEN <= t.len(),
{
    let r = (t.len() - FIXED_LEN) / ALLOCATION_LEN;
    proof { proofs::lemma_count(t@) }
    r
}

/// Whether an allocation of the MCFG `t` is for segment `s`.
fn listed(t: &[u8], s: u16) -> (r: bool)
    requires
        t.len() >= FIXED_LEN,
    ensures
        r == spec::listed(t@, s),
{
    let n = count(t);
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            n == spec::count(t@),
            FIXED_LEN + n * ALLOCATION_LEN <= t.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] allocations(t@)[j].segment != s,
        decreases n - i,
    {
        proof { proofs::lemma_within(i as int, n as int) }
        if read_u16(t, FIXED_LEN + i * ALLOCATION_LEN + 8) == s {
            assert(allocations(t@)[i as int].segment == s);
            return true;
        }
        i += 1;
    }
    false
}

/// hv-ctl's segment: FFFFh, or the highest number below it that the MCFG `t` doesn't list. `None`
/// if `t` lists every segment.
pub fn segment(t: &[u8]) -> (r: Option<u16>)
    requires
        t.len() >= FIXED_LEN,
    ensures
        r matches Some(s) ==> spec::free(t@, s),
        r is None ==> forall|u: u16| spec::listed(t@, u),
{
    let mut s: u16 = 0xffff;
    loop
        invariant
            t.len() >= FIXED_LEN,
            forall|u: u16| s < u ==> spec::listed(t@, u),
        decreases s,
    {
        if !listed(t, s) {
            return Some(s);
        }
        if s == 0 {
            assert forall|u: u16| spec::listed(t@, u) by {
                if u == 0 {
                } else {
                    assert(s < u);
                }
            }
            return None;
        }
        s -= 1;
    }
}

/// Writes the allocation of bus 0 to 0 of `segment` at `ecam` to `out[at..at + 16]`.
fn write_allocation(out: &mut [u8], at: usize, segment: u16, ecam: u64)
    requires
        at + ALLOCATION_LEN <= old(out).len(),
    ensures
        same_outside(old(out)@, final(out)@, at as int, at + ALLOCATION_LEN),
        final(out)@.subrange(at as int, at + ALLOCATION_LEN) == spec::allocation_bytes(
            segment,
            ecam,
        ),
{
    write_u64(out, at, ecam);
    let ghost based = out@;
    write_u16(out, at + 8, segment);
    let ghost segmented = out@;
    let mut k = at + 10;
    while k < at + ALLOCATION_LEN
        invariant
            at + 10 <= k <= at + ALLOCATION_LEN <= out.len(),
            same_outside(segmented, out@, at + 10, at + ALLOCATION_LEN),
            forall|x: int| at + 10 <= x < k ==> #[trigger] out@[x] == 0,
        decreases at + ALLOCATION_LEN - k,
    {
        out[k] = 0;
        k += 1;
    }
    proof {
        let s = out@.subrange(at as int, at + ALLOCATION_LEN);
        let b = spec::allocation_bytes(segment, ecam);
        assert forall|i: int| 0 <= i < ALLOCATION_LEN implies #[trigger] s[i] == b[i] by {
            assert(s[i] == out@[at + i]);
            if i < 8 {
                assert(based[at + i] == based.subrange(at as int, at + 8)[i]);
            } else if i < 10 {
                assert(segmented[at + i] == segmented.subrange(at + 8, at + 10)[i - 8]);
            } else {
                assert(out@[at + i] == 0);
            }
        }
        assert(s =~= b);
    }
}

/// Copies the fixed part and the whole allocations of the MCFG `t` to `out[off..]`, with revision
/// 1 if `t` has revision 0, and then an allocation of bus 0 to 0 of `segment` at `ecam`, and
/// returns the copy's length. Leaves `out` unchanged if `out[off..]` is shorter than the copy.
pub fn copy_mcfg(t: &[u8], segment: u16, ecam: u64, out: &mut [u8], off: usize) -> (r: Result<
    usize,
    Error,
>)
    requires
        t.len() >= FIXED_LEN,
    ensures
        r is Ok <==> off + spec::whole(t@) + ALLOCATION_LEN <= old(out).len() && spec::whole(t@)
            + ALLOCATION_LEN <= u32::MAX,
        r matches Ok(n) ==> n == spec::whole(t@) + ALLOCATION_LEN && same_outside(
            old(out)@,
            final(out)@,
            off as int,
            off + n,
        ) && spec::is_root_mcfg(t@, segment, ecam, final(out)@.subrange(off as int, off + n))
            && allocations(final(out)@.subrange(off as int, off + n)) == allocations(t@).push(
            McfgAllocation { base_address: ecam, segment, start_bus: 0, end_bus: 0 },
        ),
        r is Err ==> final(out)@ == old(out)@,
{
    let whole = FIXED_LEN + count(t) * ALLOCATION_LEN;
    if off > out.len() || out.len() - off < whole || out.len() - off - whole < ALLOCATION_LEN
        || whole > 0xffff_ffef {
        return Err(Error::Space);
    }
    let end = off + whole + ALLOCATION_LEN;
    copy(out, off, &t[..whole]);
    let ghost copied = out@;
    if out[off + 8] == 0 {
        out[off + 8] = 1;
    }
    let ghost revised = out@;
    write_allocation(out, off + whole, segment, ecam);
    let ghost written = out@;
    finish(out, off, end);
    proof {
        let c = out@.subrange(off as int, end as int);
        let w = whole as int;
        assert forall|i: int| 0 <= i < w && !(4 <= i < 10) implies #[trigger] c[i] == t@[i] by {
            assert(c[i] == out@[off + i]);
            assert(copied.subrange(off as int, off + w)[i] == copied[off + i]);
        }
        assert(c.subrange(0, 4) =~= t@.subrange(0, 4));
        assert(c.subrange(10, w) =~= t@.subrange(10, w));
        assert(copied.subrange(off as int, off + w)[8] == copied[off + 8]);
        assert(written[off + 8] == revised[off + 8]);
        assert(c[8] == out@[off + 8]);
        assert(c[8] == revised[off + 8]);
        assert forall|i: int| w <= i < c.len() implies #[trigger] c[i] == spec::allocation_bytes(
            segment,
            ecam,
        )[i - w] by {
            assert(c[i] == out@[off + i]);
            assert(written[off + i] == written.subrange(off + w, off + w + 16)[i - w]);
        }
        assert(c.subrange(w, c.len() as int) =~= spec::allocation_bytes(segment, ecam));
        proofs::lemma_allocations(t@, segment, ecam, c);
    }
    Ok(end - off)
}

} // verus!
